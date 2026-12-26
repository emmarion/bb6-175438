From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e549_gate lin3e546_gate lin3e549_bounds lin3e549_normal lin3e92_crossz lin3e83_law lin3e549_curve lin3e550_scale lin3e550_gain lin3e550_compare lin3e548_cut lin3e550_early.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition firstPrice ka x := forall u, accepts ka u <-> u<x.
Definition beyond x := x+(x-200)/180.
Lemma forward_price ka u :
 6<=ka -> accepts ka u -> rootLimit ka (callDate (beyond (S u))).
Proof.
 intros K A. destruct (lt_dec u 199) as [U|U].
 - apply safe_small;[exact K|]. unfold callDate,beyond.
   rewrite Nat.div_small by lia. lia.
 - replace (beyond (S u)) with (u+S ((S u-200)/180)) by (unfold beyond;lia).
   apply (root_lead ka u _ K A).
   unfold extraBits. rewrite Nat.Div0.div_div.
   pose proof (Nat.Div0.mul_div_le (S u-200) 180).
   pose proof (Nat.div_mod u (2*3) ltac:(lia)).
   pose proof (Nat.mod_upper_bound u (2*3) ltac:(lia)). lia.
Qed.
Lemma price_dec ka u : {accepts ka u}+{~accepts ka u}.
Proof. unfold accepts,priceTest. apply Z_lt_dec. Defined.
Theorem first_price ka : 6<=ka -> exists! x, firstPrice ka x.
Proof.
 intro K. destruct (first_over ka K) as (C & E & _).
 assert (F:~accepts ka C).
 { intro H. pose proof (proj1 (at_cut ka C _ K E) (forward_price _ _ K H)).
   unfold callDate,beyond in *. lia. }
 assert (D:forall h, ~accepts ka h -> exists x, firstPrice ka x).
 { intro h. induction h as [|h IH];intro N.
   - exists 0. intro u. split;[intro H;exact (False_rect _ (N (earlier_accepts ka 0 u K ltac:(lia) H)))|lia].
   - destruct (price_dec ka h) as [A|A];[|exact (IH A)].
     exists (S h). intro u. split.
     + intro H. destruct (lt_dec u (S h));[assumption|].
       exact (False_rect _ (N (earlier_accepts ka (S h) u K ltac:(lia) H))).
     + intro U. exact (earlier_accepts ka u h K ltac:(lia) A). }
 destruct (D C F) as (x & X). exists x. split;[exact X|].
 intros y Y. apply Nat.le_antisymm;apply Nat.nlt_ge;intro B.
 - exact (Nat.lt_irrefl y (proj1 (Y y) (proj2 (X y) B))).
 - exact (Nat.lt_irrefl x (proj1 (X x) (proj2 (Y x) B))).
Qed.
Theorem second_before_root ka x :
 6<=ka -> firstPrice ka x ->
 (pK ka<149*Z.of_nat x+2*Z.of_nat ka+636)%Z /\
 200<x /\ rootLimit ka (callDate (beyond x)).
Proof.
 intros K J.
 assert (H:(pK ka<149*Z.of_nat x+2*Z.of_nat ka+636)%Z).
 { apply Z.lt_nge. intro D. exact (Nat.lt_irrefl x (proj1 (J x) (safe_second ka x K D))). }
 split;[exact H|].
 assert (B:200<x).
 { apply (proj1 (J 200)). apply safe_second;[exact K|].
   pose proof (uK_l ka ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
   assert (A:(93100+6*Z.of_nat ka<=23*4^Z.of_nat ka)%Z).
   { clear Y H J. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia. }
 split;[exact B|]. destruct x as [|u];[lia|].
 exact (forward_price ka u K (proj2 (J u) ltac:(lia))).
Qed.
