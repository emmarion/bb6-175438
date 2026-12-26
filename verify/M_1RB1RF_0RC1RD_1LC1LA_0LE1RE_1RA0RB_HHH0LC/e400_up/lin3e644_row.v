From L3 Require lin3e267_law lin3e38_lvl lin3e39_inst lin3e41_tow lin3e42_fast lin3e537_cross lin3e550_first lin3e568_lead lin3e573_order lin3e584_plan lin3e584_row lin3e591_adjust lin3e591_orbit lin3e591_tests lin3e591_transfer lin3e592_base lin3e592_gain lin3e597_cut lin3e616_small lin3e622_link lin3e630_seed lin3e634_seed lin3e641_begin lin3e641_shift lin3e644_coeff lin3e644_transfer lin3e644_width.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e39_inst lin3e38_lvl lin3e42_fast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lin3e27_geo.lamNext lamT kapT lin3e305_room.row_scale.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e630_seed lin3e634_seed.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e573_order lin3e584_row.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque capital next_input lin3e570_row.rowPrice lin3e566_weight.childWeight.
From L3 Require Import lin3e641_shift lin3e641_begin lin3e622_link lin3e584_plan lin3e591_transfer lin3e591_orbit lin3e592_base lin3e592_gain lin3e591_adjust lin3e591_tests lin3e267_law lin3e644_width lin3e644_transfer.
Local Open Scope Z_scope.
Local Opaque lamT lin3e302_pure.factor.
From L3 Require Import lin3e644_coeff lin3e616_small lin3e597_cut lin3e568_lead lin3e550_first lin3e537_cross.
Local Open Scope nat_scope.
Local Opaque profile amount adjustment.
Definition rowFacts k z r a A :=
 provision k z r a /\ coeff z A /\
 forall t,60<=k -> roomAt k t ->
 offsetAt t (lamT (S (rowIndex z))) (capital (profile k z) r) (A*impulse k).
Lemma facts_first k a :
 k=a+7 -> rowFacts k 1 (amount k 1) a (adjustment 1).
Proof.
 intro E. assert (K:7<=k) by lia.
 destruct (first_three k K) as (L & _ & _ & F).
 split.
 - exact (conj (fifth_credit k a E) (conj (fifth_width k K) (proj1 (proj1 (lone_range _ _ (F 0 ltac:(lia))))))).
 - split.
   + split;[split;[exact (proj1 (square_adjustment 1))|apply Z.le_refl]|].
     exact (conj (adjustment_fifteen 1) (start_div 1)).
   + intros t U [J V].
     destruct (first_price k ltac:(lia)) as (x & X & _).
     destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
     pose proof (strict_limit k x y ltac:(lia) X Y ltac:(pose proof (far_price k x U X);lia)) as A.
     pose proof (account_offset k x y t 1 U X A J V) as H.
     pose proof (link_next k 0 21 3 _ (start_link k x y K X Y) L ltac:(lia)) as M.
     rewrite (proj2 (proj2 (proj2 M))) in H. exact H.
Qed.
Local Transparent profile.
Theorem facts_transfer k z r a A h :
 let d:=profile k z in
 7<=k -> rowFacts k z r (S a) A -> (h=3 \/ h=5) ->
 fourFund d r h -> fourFund d r (h+4) ->
 rowFacts k (S z) (next_input d r h) a (baseGain (lamT (S (rowIndex z))) h*A).
Proof.
 intros d K (P & C & Q) H F G.
 split;[exact (provision_next k z r h a K P H F G)|].
 split;[exact (coeff_next _ _ _ C H)|].
 intros t L [J U].
 assert (R:RegA (dP d)) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
 rewrite (delivered_mass d r (profile k (S z)) h R (profile_next k z) ltac:(lia) ltac:(destruct H as [->| ->];reflexivity) F G).
 rewrite <-Z.mul_assoc.
 exact (adjust_step h (PL k (S (S (rowIndex z)))) _ _ _ t
    (Nat.lt_le_trans _ _ _ U (sizes_grow k (rowIndex z))) (Q t L (conj J U))).
Qed.
