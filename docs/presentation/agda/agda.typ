// Agda code in raw blocks (```agda ... ```), coloured as Agda colours it.
// agda.sublime-syntax and agda.tmTheme do the lexical part (keywords,
// symbols, comments, Set).  Names are coloured by what they are, which a
// grammar cannot see, so each block is read here: a name declared at the
// left margin (`not : ...`, `data Bool`) is a definition (blue), and one
// declared inside a `data` block is a constructor (green).  Names a block
// uses but does not declare are given once, to `agda.with(...)`.
//
// Use: #show: agda.with(definitions: ("_≡_",), constructors: ("refl",))

#let agda-blue = rgb("#0000CD")
#let agda-green = rgb("#008B00")

// The words of a (mixfix) name: _≡_ is written ≡.
#let name-parts(name) = name.split("_").filter(p => p != "")

// The names a block declares, as (definitions, constructors).
#let declared(src) = {
  let defs = ()
  let cons = ()
  let in-data = false
  for line in src.split("\n") {
    if line.trim() == "" { continue }
    let indented = line.starts-with(" ")
    if not indented {
      let data = line.match(regex("^(?:data|record)\s+(\S+)"))
      in-data = line.starts-with("data")
      // A signature names plain words before its colon; a clause
      // (`Valid P = ...`) defines its first word.
      let sig = line.match(regex("^([^\s(){};=]+(?:\s+[^\s(){};=]+)*?)\s+:\s"))
      let clause = line.match(regex("^([^\s(){};=]+)\s[^:]*?\s=\s"))
      if data != none {
        defs.push(data.captures.at(0))
      } else if sig != none {
        defs += sig.captures.at(0).split(" ")
      } else if clause != none {
        defs.push(clause.captures.at(0))
      }
    } else if in-data {
      let sig = line.match(regex("^\s+(\S+(?:\s+\S+)*?)\s+:\s"))
      if sig != none { cons += sig.captures.at(0).split(" ").filter(c => c != "") }
    }
  }
  (defs, cons)
}

// A regex matching any of the names as whole words, longest first, so
// that not-not is not read as not.
#let names-regex(names) = {
  let words = names.map(name-parts).flatten().dedup()
  let words = words.sorted(key: w => -w.len())
  let escape(w) = w.replace(regex("[\\\\.^$|?*+()\[\]{}]"), m => "\\" + m.text)
  let wrap(w) = {
    let e = escape(w)
    if w.match(regex("^\w")) != none { e = "\\b" + e }
    if w.match(regex("\w$")) != none { e = e + "\\b" }
    e
  }
  regex(words.map(wrap).join("|"))
}

#let agda(definitions: (), constructors: (), body) = {
  set raw(syntaxes: "agda.sublime-syntax", theme: "agda.tmTheme")
  show raw.where(lang: "agda"): it => {
    let (defs, cons) = declared(it.text)
    let defs = defs + definitions
    let cons = cons + constructors
    show: body => if defs == () { body } else {
      show names-regex(defs): set text(fill: agda-blue)
      body
    }
    show: body => if cons == () { body } else {
      show names-regex(cons): set text(fill: agda-green)
      body
    }
    it
  }
  body
}
