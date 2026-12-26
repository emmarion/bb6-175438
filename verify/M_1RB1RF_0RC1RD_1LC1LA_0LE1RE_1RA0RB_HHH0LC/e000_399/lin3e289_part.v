From L3 Require lin3e257_budget lin3e257_counts lin3e257_forget lin3e257_jump lin3e257_peak lin3e258_scale lin3e259_index lin3e263_scheme lin3e287_limit lin3e287_orbit lin3e288_class lin3e288_lifts lin3e288_row lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e258_scale lin3e257_counts lin3e263_scheme lin3e257_jump lin3e257_peak lin3e287_orbit lin3e287_limit lin3e288_lifts lin3e288_class lin3e288_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition maximum d q r v :=
 0<q -> (sizeTest d (jumpR d r v (q-1))<=dM d)%Z.
Definition partial d q r v :=
 maximum d q r v /\ (4<=q -> collision d (jumpR d r v 3)).
Local Opaque sizeTest jumpR atR collision lin3e273_local.payable.
Lemma earlier d q r v :
 LvD d -> nonneg d (r,v) -> maximum d q r v ->
 forall i,i<q -> (sizeTest d (atR d i (r,v))<=dM d)%Z.
Proof.
 intros D H M i B. specialize (M ltac:(lia)).
 pose proof (proj1 (proj2 D)) as L. rewrite jump_exact in M by exact L.
 exact (Z.le_trans _ _ _ (peak d _ i (q-1) L H ltac:(lia)) M).
Qed.
Lemma partial_needed d q r v :
 LvD d -> row_paid d r v q -> partial d q r v.
Proof.
 intros D P. pose proof (proj1 (proj2 D)) as L.
 split;intro H;rewrite jump_exact by exact L.
 - exact (proj1 (proj1 (pay_split _ _) (P (q-1) ltac:(lia)))).
 - exact (proj2 (proj1 (pay_split _ _) (P 3 H))).
Qed.
Theorem partial_row d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> regular d -> gates d ->
 (row_paid d r (brief s) q <-> partial d q r (brief s)).
Proof.
 intros D E K J H R B A C W F. split;[apply partial_needed;exact D|].
 pose proof (input_nonneg _ _ _ D H R) as N.
 pose proof (proj1 (proj2 D)) as L.
 assert (Z0:phaseR (brief s)=0) by exact (eq_trans (proj1 (proj2 A)) C).
 intros [M First] i I0. apply pay_split.
 pose proof (earlier d q r _ D N M) as Cap. split;[exact (Cap i I0)|].
 apply at_collision. rewrite phase_at,Z0,Nat.add_0_l. intro X.
 pose proof (Nat.div_mod i 4 ltac:(lia)).
 set (p:=S (i/4)).
 assert (P:0<p) by (unfold p;lia).
 assert (Eq:4*p-1=i) by (unfold p;lia).
 assert (T:endpoints d p r (brief s)).
 { split;[rewrite Eq,jump_exact by exact L;exact (Cap i I0)|apply First;lia]. }
 pose proof (proj2 (endpoint_prices _ _ _ _ _ _ _ p D E K J H R B A C P W F) T) as U.
 exact (proj2 (proj1 (pay_split _ _) (proj2 (price_equiv _ _ _ p L N Z0 P) U i ltac:(lia)))).
Qed.
