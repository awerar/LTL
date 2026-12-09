#import "@preview/touying:0.8.0": *
#import themes.metropolis: *

#import "@preview/numbly:0.1.0": numbly

#show: metropolis-theme.with(
  aspect-ratio: "16-9",
  footer: self => self.info.institution,
  config-info(
    title: [A decision procedure for Linear Temporal Logic in Agda],
    //subtitle: [Subtitle],
    author: [Alexander Wahlsten],
    date: datetime.today(),
  ),
)

#set heading(numbering: numbly("{1}.", default: "1.1"))

#title-slide()

== Outline <touying:hidden>

#components.adaptive-columns(outline(title: none, indent: 1em))

= Linear Temporal Logic (LTL)

== Short Project Description



== What is 

a

== Derivation Rules

a

