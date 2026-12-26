From L3 Require lin3e20_zone lin3e212_cost lin3e212_merge lin3e214_end lin3e227_upper lin3e297_threshold lin3e306_descend lin3e306_gap lin3e34_tr lin3e41_tow lin3e42_fast lin3e525_tick lin3e536_flow lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e42_fast lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap.
From L3 Require Import lin3e297_threshold lin3e227_upper lin3e525_tick lin3e306_gap lin3e306_descend lin3e212_cost lin3e212_merge lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.bill tollL.
From L3 Require Import lin3e536_flow lin3e41_tow lin3e34_tr lin3e214_end lin3e93_sweep.
Local Open Scope Z_scope.
Lemma budget_max d r rs : budgeted d r rs -> 0<=dM d.
Proof.
 intros [(_ & _ & _ & L & _) [_ [A B]]].
 destruct rs as [|x xs].
 - change (newL (dP d) r []) with [r] in B. inversion B as [|? ? [[U V] _] _]. lia.
 - inversion A as [|? ? [U V] _]. lia.
Qed.
Lemma gap_too_small C r M : RegA C -> narrowSeed C r -> 0<=M ->
 Z.of_N (Z.to_N (r-tollL C))<MRof C M+4.
Proof.
 intros R [H U] A. pose proof (lin3e297_threshold.merge_floor C M R A).
 replace (PEof C) with (4+(C+C))%nat in U by (unfold PEof;lia).
 rewrite p4plus in U. change (p4 4) with 256 in U. rewrite Z2N.id by lia. lia.
Qed.
Theorem no_upper_merge C r x z : RegA C -> narrowSeed C r ->
 ~Rise C x [([sixGap C],Some (Z.to_N (r-tollL C)),None)] z.
Proof.
 intros R H T. inversion T;subst.
 match goal with
 | A:budgeted ?d ?v ?rs, B:readyGap ?d _ |- _ =>
   pose proof (gap_too_small _ _ _ R H (budget_max d v rs A)) as L;
   destruct B as [_ [_ V]];exact (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ V L))
 end.
Qed.
Theorem merge_debt C r x : RegA C -> narrowSeed C r -> 0<=x ->
 let h:=left_gap C r in
 short_gap C r /\ 3*p4 (PEof C)<4*lin3e306_gap.deficit C x h.
Proof.
 intros R [H U] X h.
 pose proof (lin3e212_cost.merge_floor C R x X) as F. rewrite <-p4_eq in F.
 change (p4 (PEof C)<debit C x) in F.
 unfold short_gap,lin3e306_gap.deficit,h,left_gap. lia.
Qed.
