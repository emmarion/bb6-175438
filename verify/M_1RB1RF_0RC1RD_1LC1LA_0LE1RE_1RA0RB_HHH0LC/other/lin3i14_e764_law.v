From L3 Require lin3e221_loop lin3e653_site lin3e764_clock lin3e764_law lin3e764_map lin3i14_e655_edge lin3i14_e682_law lin3i14_e764_keep.
From Coq Require Import Arith Lia NArith ZArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e653_site lin3i14_e655_edge lin3i14_e682_law lin3e764_clock lin3i14_e764_keep lin3e764_map.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque atCutoff pinnedZ lin3e763_chain.windowRows ordinary.
From L3 Require Import lin3e764_law.
Local Transparent pinnedZ atCutoff.
Lemma exact_shift n z R dst :
 let k:=level n in z+7<=k -> lastTail k (k-7) R -> pinnedZ z n (selectZ k z) R dst ->
 atCutoff n (cutoffZ k z) dst.
Proof.
 intros k L T (P & M & _ & F & _ & J & G & a & b & t & E).
 rewrite arithmetic_site by exact L. unfold readingZ,atCutoff.
 exists (row (selectZ k z)),(initial (selectZ k z)),R. exists G,a,b,t.
 exact (conj P (conj M (conj F (conj J (conj T E))))).
Qed.
