From L3 Require lin3e40_w4 lin3e41_tow lin3e42_fast lin3e573_order lin3e584_row lin3e586_gain lin3e586_orbit lin3e587_edge lin3e630_seed lin3e634_seed lin3e641_band lin3e641_seed lin3e641_shift lin3e644_floor lin3e644_width.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e40_w4 lin3e42_fast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lin3e27_geo.lamNext lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale.
From L3 Require Import lin3e586_orbit.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lin3e39_inst.lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
From L3 Require Import lin3e586_gain lin3e641_seed.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e630_seed lin3e634_seed.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e573_order lin3e584_row.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque capital next_input lin3e570_row.rowPrice lin3e566_weight.childWeight.
From L3 Require Import lin3e641_shift lin3e644_floor lin3e644_width lin3e641_band lin3e587_edge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e584_plan.amount.
Local Transparent capital.
Definition provision k z r a :=
 let d:=profile k z in let i:=S (rowIndex z) in
 rowCredit k i d r a /\ deep_div i (capital d r) /\ (dlo d<=r)%Z.
Lemma provision_next k z r h a :
 let d:=profile k z in let s:=next_input d r h in
 7<=k -> provision k z r (S a) -> (h=3 \/ h=5) ->
 fourFund d r h -> fourFund d r (h+4) ->
 provision k (S z) s a.
Proof.
 intros d s K (Credit & V & _) H F G.
 set (e:=profile k (S z)). set (i:=S (rowIndex z)).
 pose proof (profile_next k z) as N. fold d e in N.
 assert (R:RegA (dP d)) by exact (regA_PL k (S i) ltac:(lia)).
 split;[exact (credit_transfer _ _ _ _ _ _ _ Credit R N H F G)|].
 pose proof (delivered_mass d r e h R N ltac:(lia) ltac:(destruct H as [->| ->];reflexivity) F G) as M.
 fold s in M. fold d i in V,Credit. destruct Credit as (P & L & _ & B).
 rewrite L,P in M. split.
 - change (deep_div (S i) (capital e s)). rewrite M. exact (inherit_div i _ h _ V H).
 - assert (J:(2<=dlam e)%Z) by exact (lamT_ge (S i)).
   apply (proj2 (price_order _ (dkap e) _ _ J)).
   change (capital e (dlo e)<=capital e s)%Z. rewrite M. unfold e at 2.
   rewrite profile_low.
   exact (any_floor k i _ h ltac:(lia) (proj1 B) H).
Qed.
Lemma provision_bounds k z r a :
 7<=k -> provision k z r a -> LvD (profile k z) ->
 lin3e587_edge.inRange (profile k z) r (bound_age a).
Proof.
 intros K (C & _ & L) D. split;[exact L|].
 exact (credit_high k _ _ _ _ _ ltac:(lia) C D eq_refl (le_n _)).
Qed.
