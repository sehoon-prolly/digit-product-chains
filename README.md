# Decimal digit-product chains with unbounded steps

Lean formalization by **Sehoon Kim** with OpenAI Codex. See [authorship and automation](formalization.yaml).

Let $P(n)$ be the product of the decimal digits of a positive integer $n$.
Start at $m$ and repeatedly replace the current number $n$ by $n+P(n)$.
When the product stays equal to a positive integer $p$ for $L$ terms,
those terms form an arithmetic progression

$$
m,\ m+p,\ \ldots,\ m+(L-1)p, \qquad P(m+ip)=p\quad (0\le i<L).
$$

The positivity condition excludes zero digits. [OEIS A340907](https://oeis.org/A340907)
lists the starts of such triples. We give answers to three questions in its
comments and prove that **the starts and the digit products can simultaneously
exceed any prescribed bound** in all three constructions.

## Three questions and their answers

| Question | Answer | Start | Step |
| --- | --- | ---: | ---: |
| Can the chain continue for a fourth term? | Yes | 9841111165832171 | 2903040 |
| Must a triple's step be divisible by 36? | No, the remainder can be 12 | 8777211182711186 | 29503488 |
| Can two triple starts differ by less than 6? | Yes, the minimum gap is 1 | 9977411231157611 | 20003760 |
| Second start in the same pair | The very next integer | 9977411231157612 | 40007520 |

For example, the four terms are

```text
9841111165832171
9841111168735211
9841111171638251
9841111174541291
```

Each row has digit product 2903040, also the difference between successive
rows. The adjacent starts in the table belong to two different progressions.
Because no integer lies between them, they are consecutive in the sequence.
We make no claim about the least witnesses or the maximum chain length.

## Why the steps are unbounded

Prepending ones to equal-width terms preserves their digit products. For the
stronger assertion we need the products to grow along with the starts.
For a positive integer $n$ of width $w$, write **25** before its decimal
expansion and **1** after it. The resulting number is

$$
T_w(n)=10(25\cdot10^w+n)+1.
$$

The digits give $P(T_w(n))=10P(n)$. Within a block of numbers of the same
width, every difference also scales by ten. All the transformed terms have
width $w+3$, so the rule can be iterated. Applying the rule to the first
two examples yields four-term chains and exceptional triples with unbounded
steps. The residue is preserved because $10\cdot12\equiv12\pmod{36}$.

### Keeping a gap of one

Applying the rule directly to adjacent starts would increase their gap to ten.
Instead remove the units digit and work with a common decimal block. Take

$$
x=997741123115761,\qquad q=2000376.
$$

The four blocks $x+iq$ for $i\in\{0,1,2,4\}$ have the same width and
digit product $10q$. For $u\in\{1,2\}$ the three numbers

$$
10(x+juq)+u,\qquad j=0,1,2,
$$

have common digit product and step $10uq$. The two starts are $10x+1$ and
$10x+2$. Replacing $x$ by $T_w(x)$ and $q$ by $10q$ preserves the four
block conditions. Restoring the two units digits gives adjacent starts
with both products multiplied by ten. This proves that the sharp gap occurs
at arbitrarily large digit products.

## Verification

[Challenge.lean](Challenge.lean) states five theorems independently of the
search. [Solution.lean](Solution.lean) supplies the proofs in namespace
`DigitChains`. The recursion uses the empty product 1 at zero internally.
The positivity hypotheses on all starts ensure that this convention does
not change any mathematical claim.

| Lean declaration | What is checked |
| --- | --- |
| `four_terms` | A positive four-term chain |
| `exception36` | A triple with product indivisible by 36 |
| `consecutive` | Two adjacent triple starts |
| `large_steps` | Unbounded starts and steps for the four-term and remainder-12 constructions |
| `large_consecutive` | Adjacent starts with both products arbitrarily large |

The first three proofs use kernel reduction on explicit integers. The other
two use induction, including a proof of the product rule for concatenating
decimal blocks. The only `sorry` placeholders are the statements in Challenge.
The proofs do not depend on the search code or external tables.

With [elan](https://github.com/leanprover/elan), Python 3.9+ and a C++17
compiler, run the following commands from the project root.

```bash
bash scripts/check.sh
c++ -std=c++17 -O3 scripts/find.cpp -o .cache/find
.cache/find > .cache/witnesses.txt
diff -u scripts/witnesses.txt .cache/witnesses.txt
```

The script checks the theorem types and definitions, permitted axioms,
Lean kernel replay, con-ron and NanoDa. The Python check uses decimal
strings to test the seeds and 20 further iterations independently.
The toolchain is pinned and the Lean project uses only the standard library.

## Search and provenance

[The search](scripts/find.cpp) enumerates candidate products of up to 16
nonzero digits. It restricts the search to multiples of six and builds
the three numbers from right to left. At each position the addition
carries determine two of the digits from the first. Every partial product
must divide the target. When both carries vanish, the remaining prefix
is common, so all three remaining product factors must agree. The search
stops after obtaining witnesses. It is not a test of minimality.

[Prior work and search limits](PRIOR_WORK.md) records the earlier examples
and the scope of the literature check. [formalization.yaml](formalization.yaml)
records authorship, AI assistance and review. The project owner directed
the study. OpenAI Codex agents selected the questions, found the examples,
developed the constructions and implemented the proofs and tests.
Independent human review is pending.
