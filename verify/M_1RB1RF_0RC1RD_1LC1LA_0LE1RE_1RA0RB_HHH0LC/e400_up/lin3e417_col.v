From L3 Require lin3e257_budget lin3e257_counts lin3e257_forget lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_age lin3e27_geo lin3e283_age lin3e283_scheme lin3e287_test lin3e312_equiv lin3e38_up lin3e390_depth lin3e391_top lin3e416_bits lin3e417_pass lin3e41_tow.
From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e38_up lin3e257_forget lin3e257_budget lin3e258_scale lin3e391_top lin3e416_bits lin3e259_linked lin3e259_shape lin3e258_forecast lin3e257_counts lin3e257_free lin3e263_age lin3e283_age lin3e283_scheme lin3e287_test lin3e390_depth lin3e417_pass lin3e312_equiv.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma double_cost l b : valuation l b -> valuation (lamNext l) (2*b).
Proof.
 intro V. unfold lamNext. replace (2*b) with ((b+0)*2) by ring.
 apply power_cost;[apply product_cost;[exact V|]|lia].
 split;[lia|]. exists (muL l). split;[|ring].
 apply bezout_rel_prime. apply Bezout_intro with (2-2*l) 1. unfold muL. ring.
Qed.
Fixpoint need_bits h z Q b k :=
 match h with
 | O=>k
 | S j=>transfer_cost b (countAt (source z) Q)+need_bits j (over z) (age z Q) (2*b) k
 end.
Lemma need_positive h z Q b k :
 0<=b -> 0<=k -> 0<=need_bits h z Q b k.
Proof.
 revert z Q b. induction h as [|j IH];intros z Q b B K;[exact K|].
 cbn [need_bits]. unfold transfer_cost.
 specialize (IH (over z) (age z Q) (2*b) ltac:(lia) K).
 pose proof (Nat2Z.is_nonneg (countAt (source z) Q)). nia.
Qed.
Local Opaque weight lin3e259_origin.incoming first_input.
Theorem top_bits h (D:nat->lin3e41_tow.ldat) z Q r s t top b k :
 let ds:=descriptors h D in
 TowD ds -> fixedClass (D 0%nat) -> TInv ds (s::t) -> Firstd (D 0%nat) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> zero_dates h z Q ->
 valuation (dlam (D 0%nat)) b -> 0<=k ->
 (2^need_bits h z Q b k|weight (D 0%nat) r) ->
 (2^k|weight (D h) (top_input h D z Q r)).
Proof.
 revert D z Q r s t b. induction h as [|h IH];intros D z Q r s t b ds L K T F X W V B Div.
 - exact Div.
 - destruct X as [A Next]. destruct t as [|p t];[contradiction|].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (proj2 (linked_summary (D 0%nat) (D 1%nat) s u r (proj1 L) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [P M].
   assert (Phase:phaseR (brief s)=0%nat) by (rewrite P;exact (proj1 W)).
   rewrite brief_phase in P. rewrite marker_brief in M. rewrite P,M,(proj1 W) in E.
   assert (Inc:first_input (D 0%nat) z Q r=u) by exact E.
   cbn [top_input]. rewrite Inc.
   assert (Y:valuation (dlam (D 1%nat)) (2*b)).
   { rewrite (proj1 (proj2 J)). apply double_cost. exact V. }
   apply (IH (fun j=>D (S j)) (over z) (age z Q) u p t (2*b)
    (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
    (initial_first _ _ _ _ _ J Init) Next (proj2 W) Y B).
   refine (digit_pass _ _ _ _ _ _ _ J (proj1 T) F (proj1 Init) Phase V Y _ _).
   + apply need_positive;[exact (proj1 Y)|exact B].
   + rewrite M. exact Div.
Qed.
