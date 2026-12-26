From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_index lin3e259_linked lin3e259_shape lin3e263_scheme lin3e283_age lin3e283_scheme lin3e287_test lin3e288_class lin3e288_lifts lin3e288_table lin3e289_lower lin3e289_part lin3e290_peak lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e259_index lin3e257_free.
Import ListNotations.
From L3 Require Import lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e263_scheme lin3e283_age lin3e283_scheme lin3e287_test lin3e288_lifts lin3e288_class lin3e288_table lin3e289_part lin3e289_lower lin3e290_peak.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint sized n (D:nat->ldat) z Q r q {struct n} :=
 let d:=D 0 in
 match n with
 | 0=>fits_at d (source z) Q r q
 | S k=>fits_at d (source z) Q r q /\
         sized k (fun i=>D (S i)) (over z) (age z Q) (first_input d z Q r) (q/4)
 end.
Lemma prefix_size d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> regular d -> gates d ->
 (partial d q r (brief s) <-> fits_at d mode Q r q).
Proof.
 intros D E K J H R B A C W F.
 rewrite <-(partial_row d e s r u mode Q q D E K J H R B A C W F).
 exact (row_maximum d e s r u mode Q q D E K J H R B A W F).
Qed.
Local Opaque fits_at partial lin3e259_origin.incoming lin3e259_origin.recover betweenD fixedClass regular gates.
Theorem sizes_exact n (D:nat->ldat) z Q r v s t q :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> synced n z Q q -> uniform n D ->
 (cost_at n D z Q r v q <-> sized n D z Q r q).
Proof.
 revert D z Q r s t q. induction n as [|n IH];intros D z Q r s t q ds L K T R X W G.
 - destruct X as [B [_ <-]]. exact (last_test (D 0) (source z) Q r (brief s) q (proj1 L) B).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   assert (Z0:clockAt Q=0) by exact (proj1 (proj1 W)).
   cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   destruct (G 0 ltac:(lia)) as [V F].
   cbn [cost_at sized]. rewrite (proj1 E),(proj2 E).
   apply both_tests.
   + exact (prefix_size (D 0) (D 1) s r u (source z) Q q
       (proj1 L) (proj1 (proj2 (proj2 L))) K J (proj1 T) R (proj1 Init) B Z0 V F).
   + exact (IH (fun i=>D (S i)) (over z) (age z Q) u b t (q/4)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) (fun i H=>G (S i) ltac:(lia))).
Qed.
