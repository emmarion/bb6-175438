From L3 Require lin3e267_law lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e42_fast lin3e573_order lin3e584_row lin3e586_gain lin3e586_orbit lin3e630_seed lin3e634_seed lin3e641_shift lin3e644_coeff lin3e644_floor lin3e644_row lin3e644_width lin3e783_test lin3e783_width.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e267_law lin3e38_lvl lin3e39_inst lin3e41_tow lin3e573_order lin3e584_row lin3e644_row lin3e644_width lin3e644_coeff lin3e641_shift lin3e783_width lin3e783_test lin3e630_seed lin3e42_fast lin3e40_w4 lin3e644_floor lin3e586_gain lin3e586_orbit lin3e634_seed.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT profile lin3e584_plan.amount lin3e570_row.rowFund.
Theorem return_facts k z r a A :
 let d:=profile k z in let s:=next_input d r 5 in
 7<=k -> rowTerms k z r (S a) A ->
 fourFund d r 5 -> fourFund d r 9 ->
 rowFacts k (S z) s a (baseGain (lamT (S (rowIndex z))) 5*A).
Proof.
 intros d s K ((Credit & V & Low) & CF & Q) F G.
 set (e:=profile k (S z)). set (i:=S (rowIndex z)).
 pose proof (profile_next k z) as N. fold d e in N.
 assert (R:RegA (dP d)) by exact (regA_PL k (S i) ltac:(lia)).
 pose proof (delivered_mass d r e 5 R N ltac:(lia) eq_refl F G) as M.
 fold s in M. fold d i in V,Credit. destruct Credit as (P & L & U & B).
 rewrite L,P in M.
 split.
 - split;[exact (credit_transfer k i d r e 5 a (conj P (conj L (conj U B))) R N (or_intror eq_refl) F G)|].
   split.
   + change (deep_div (S i) (capital e s)). rewrite M. exact (restore_div i _ _ V).
   + assert (J:(2<=dlam e)%Z) by exact (lamT_ge (S i)).
     apply (proj2 (price_order _ (dkap e) _ _ J)).
     change (capital e (dlo e)<=capital e s)%Z. rewrite M. unfold e at 2.
     rewrite profile_low. exact (any_floor k i _ 5 ltac:(lia) (proj1 B) (or_intror eq_refl)).
 - split;[exact (coeff_next _ _ 5 CF (or_intror eq_refl))|].
   intros t T [H J]. fold e s. rewrite <-Z.mul_assoc,M.
   exact (adjust_step 5 (PL k (S i)) _ _ _ t
     (Nat.lt_le_trans _ _ _ J (sizes_grow k (rowIndex z))) (Q t T (conj H J))).
Qed.
