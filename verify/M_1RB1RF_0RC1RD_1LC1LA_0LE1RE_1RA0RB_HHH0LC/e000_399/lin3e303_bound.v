From L3 Require lin3e257_counts lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_age lin3e27_geo lin3e283_age lin3e283_scheme lin3e287_clock lin3e287_test lin3e288_table lin3e290_sizes lin3e302_limit lin3e302_rise lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e257_free lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e283_age lin3e283_scheme lin3e287_clock lin3e287_test lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e290_sizes lin3e302_rise lin3e302_limit lin3e27_geo.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint tower_bound n (D:nat->ldat) z Q {struct n} : Z :=
 let d:=D 0 in let C:=limit d (source z) Q (4^S n) in
 match n with
 | 0=>C
 | S p=>Z.min C (pull (dP d) (dlam d) (countAt (source z) Q)
      (tower_bound p (fun i=>D (S i)) (over z) (age z Q)))
 end.
Local Opaque vL first_input lin3e257_budget.betweenD pull limit lin3e290_peak.fits_at upward.
Theorem single_bound n (D:nat->ldat) z Q r s t top :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> on_time n z Q ->
 (sized n D z Q r (4^S n) <->
   (vL (dlam (D 0%nat)) (dkap (D 0%nat)) r<=tower_bound n D z Q)%Z).
Proof.
 revert D z Q r s t. induction n as [|n IH];intros D z Q r s t ds L K T R X W.
 - exact (limit_test (D 0) (source z) Q r 4 (proj1 L) ltac:(lia)).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary (D 0) (D 1) s u r (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   assert (Inc:first_input (D 0) z Q r=u) by exact (proj2 E).
   assert (Y:4^S (S n)/4=4^S n).
   { rewrite (Nat.pow_succ_r' 4 (S n)),Nat.mul_comm,Nat.div_mul by lia. reflexivity. }
   pose proof (first_weight (D 0) (D 1) s r u (proj1 L) J (proj1 T) R (proj1 Init)
     (eq_trans (proj1 (proj2 B)) Z0)) as Transfer.
   rewrite M in Transfer.
   pose proof (IH (fun i=>D (S i)) (over z) (age z Q) u b t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W)) as Next.
   cbn [sized tower_bound]. rewrite Y,Inc,Next,Transfer.
   rewrite Z.min_glb_iff.
   apply both_tests.
   + apply limit_test;[exact (proj1 L)|pose proof (Nat.pow_nonzero 4 (S (S n)) ltac:(lia));lia].
   + apply pull_exact. exact (proj1 (proj2 (proj1 L))).
Qed.
