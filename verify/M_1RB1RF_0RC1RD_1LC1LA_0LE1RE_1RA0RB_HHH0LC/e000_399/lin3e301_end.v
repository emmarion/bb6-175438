From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e257_jump lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e283_age lin3e283_scheme lin3e287_clock lin3e287_limit lin3e287_test lin3e288_class lin3e288_group lin3e288_lifts lin3e290_sizes lin3e298_table lin3e300_group lin3e301_hit lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e283_age lin3e283_scheme lin3e257_jump lin3e287_limit lin3e288_lifts lin3e288_class lin3e288_group lin3e287_clock lin3e287_test.
Import ListNotations.
From L3 Require Import lin3e298_table lin3e290_sizes lin3e301_hit lin3e300_group.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque fixedClass regular loaded lin3e290_peak.fits_at jumpR collision first_input.
Theorem end_collision n (D:nat->ldat) z Q r s t v :
 let ds:=D 0::row_tail n D in let d:=D n in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> on_time n z Q ->
 regular d -> lin3e288_lifts.gates d -> loaded d v ->
 sized n D z Q r (4^S n) ->
 collision d (jumpR d (terminal_input n D z Q r) v 3) /\
 loaded d (new_top d (terminal_input n D z Q r) v).
Proof.
 revert D z Q r s t. induction n as [|n IH];intros D z Q r s t ds d L K T R X W Reg Gates Load H.
 - destruct X as [B [_ <-]]. exact (loaded_collision _ _ _ _ _ (proj1 L) K (proj1 T)
    R Reg Gates Load B (proj1 W) H).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   destruct H as [_ Fit].
   assert (Y:4^S (S n)/4=4^S n).
   { rewrite (Nat.pow_succ_r' 4 (S n)),Nat.mul_comm,Nat.div_mul by lia. reflexivity. }
   rewrite Y,(proj2 E) in Fit. cbn [terminal_input]. rewrite (proj2 E).
   exact (IH (fun i=>D (S i)) (over z) (age z Q) u b t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) Reg Gates Load Fit).
Qed.
