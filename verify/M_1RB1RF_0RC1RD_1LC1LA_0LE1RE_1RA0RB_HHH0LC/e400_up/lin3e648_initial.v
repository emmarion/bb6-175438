From L3 Require lin3e550_first lin3e568_lead lin3e584_plan lin3e584_row lin3e585_unit lin3e591_orbit lin3e597_cut lin3e598_fund lin3e599_bill lin3e616_small lin3e641_begin lin3e644_row lin3e644_width lin3e647_price lin3e648_mark lin3e648_rules lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lin3e27_geo.lamNext lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lin3e39_inst.lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.capital lin3e634_seed.next_input lin3e570_row.rowPrice lin3e566_weight.childWeight.
From L3 Require Import lin3e641_begin lin3e584_plan lin3e585_unit lin3e9_inv lin3e591_orbit lin3e644_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e302_pure.factor.
From L3 Require Import lin3e616_small lin3e597_cut lin3e568_lead lin3e550_first lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque profile amount adjustment.
From L3 Require Import lin3e644_row lin3e648_mark lin3e648_rules lin3e599_bill lin3e598_fund lin3e585_unit lin3e647_price lin3e93_sweep.
Local Open Scope nat_scope.
Lemma fourth_facts k a :
 k=a+7 -> rowFacts k 0 (amount k 0) (S a) (adjustment 0).
Proof.
 intro E. assert (K:7<=k) by lia.
 destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 split.
 - split;[exact (fourth_credit k a E)|].
   split;[|exact (proj1 (proj1 (fourth_band k x y K X Y)))].
   pose proof (digits_four k x y _ K X Y (le_n _)) as V. rewrite <-(initial_plan k y 0 0) in V.
   pose proof (proj2 (width15 127 _ _ V) ltac:(change (128<=185)%nat;lia)) as H.
   apply Z.mod_divide in H;[|unfold mZ;apply Z.pow_nonzero;lia].
   unfold deep_div. rewrite p4_eq. exact H.
 - split;[exact (initial_coeff 0)|]. intros t U [J V].
   pose proof (strict_limit k x y ltac:(lia) X Y ltac:(pose proof (far_price k x U X);lia)) as A.
   pose proof (account_offset k x y t 0 U X A J V) as H.
   rewrite (proj2 (proj2 (proj2 (start_link k x y K X Y)))) in H. exact H.
Qed.
Theorem initial_rules k a h :
 k=a+7 -> rowRules (profile k 0) (amount k 0) h /\ rowRules (profile k 1) (amount k 1) h.
Proof.
 intro E. split.
 - exact (profile_rules k 0 _ _ _ h ltac:(lia) ltac:(lia) (fourth_facts k a E) (fun _=>eq_refl)).
 - exact (profile_rules k 1 _ _ _ h ltac:(lia) ltac:(lia) (facts_first k a E) (fun _=>eq_refl)).
Qed.
