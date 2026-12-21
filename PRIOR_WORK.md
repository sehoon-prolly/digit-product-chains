# Prior work and search limits

Checked on 21 December 2026 (Korea Standard Time), before the public release.

## What was known

- [The 66th Moscow Mathematical Olympiad, grade 8, problem 2](https://mmo.mccme.ru/2003/resh/8.htm)
  used a pair with equal digit products and a prefix of ones to reach a
  prescribed number of digits in 2003. See also [OEIS A327750](https://oeis.org/A327750).
- In [a 2011 comment by Jazz on Marek Penszko's *Pary flirtujące*](https://blog.polityka.pl/penszko/2011/09/03/pary-flirtujace/#comment-155527),
  the three numbers 262713, 263217 and 263721 already occur. Their common
  digit product and step are 504.
- Bernard Schott introduced [OEIS A340907](https://oeis.org/A340907) in
  January 2021. Its [discussion history](https://oeis.org/history?seq=A340907)
  records unsuccessful searches for a fourth term by Michel Marcus and
  Amiram Eldar, the latter through four billion. In February 2021 David A.
  Corneth asked about divisibility by 36 and gaps below six.
  See the [archived text](https://github.com/oeis/oeisdata/blob/571197984aeda7b8b680fe3a1f6a43f9898cd441/seq/A340/A340907.seq).
- We checked [Corneth's table](https://oeis.org/A340907/b340907.txt) of
  10,000 starts ending at 1538351994. All qualify. None starts a four-term
  chain, every product is divisible by 36 and the smallest listed gap
  is six, first at 56516718. We also compared the table against direct
  enumeration through one million. This checks the table and gives no
  exclusion bound beyond the enumerated range.

To reproduce the table check without redistributing the data, download the
linked table separately and run `python3 scripts/verify.py /path/to/b340907.txt`.

## What the searches establish

We checked the entries and histories for A340907, A327750 and A340908,
searched public GitHub code and the Palomar registry, and looked for papers
and mathematical discussions indexed on the web. Queries included the OEIS
identifiers, terminology for equal digit-product progressions, the authors'
names, and the exact witness integers. Public GitHub code searches for the
four starts returned no exact matches. The pre-release Palomar search for
[A340907](https://data.palomar-registry.org/api/v1/results?q=A340907)
returned no entries. Search results can change after publication.

We found no earlier explicit answers to these three questions in the sources
checked. In particular, the old SeqFan archives could not be checked in full.
Unindexed work, different witnesses, alternate formulations and private
discoveries could all escape the search. We make no claim of world priority.
