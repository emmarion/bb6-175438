From L3 Require lin3e103_asc lin3e20_zone lin3e316_wide lin3e318_three lin3e41_tow lin3e530_ledger lin3e544_head lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e664_solid lin3e672_lean lin3e695_drop lin3e716_iter lin3e716_rear lin3e716_turn lin3e766_roll.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e318_three lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e695_drop lin3e716_rear lin3e103_asc lin3e716_turn.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e544_head lin3e316_wide lin3e716_iter.
Import ListNotations.
From L3 Require Import lin3e664_solid.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_upper.tollL lin3e9_unit.KR valueAt passGaps rowIn lin3e9_unit.AP.
Local Open Scope nat_scope.
Local Opaque rowPrice.
From L3 Require Import lin3e766_roll lin3e716_turn lin3e103_asc lin3e20_zone lin3e672_lean lin3e716_rear lin3e716_iter lin3e664_prefix lin3e695_drop lin3e594_prefix lin3e544_head lin3e530_ledger lin3e573_order lin3e316_wide.
Local Open Scope nat_scope.
Lemma walk_flat P x pre R post T A B :
 A=runsZ P pre R -> runsZ P post T=B ->
 walks P x pre R post T -> walks P x [] A [] B.
Proof.
 intros -> <- H. unfold walks,AscW,AscWR,denZ. cbn [runsZ]. exact H.
Qed.
Local Transparent valueAt.
Lemma saved_start d r u :
 viable d r -> rapid d -> (forall i,i<u -> (rowPrice d r i<=dM d)%Z) ->
 intact d r u (u/2).
Proof.
 intros (D & A & C & _) (_ & _ & _ & Cap & _) Old.
 unfold intact,solid,saved,ledger,tagged.
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (Nat.div_mod u 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 assert (J:i<=(u-1)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (Nat.Div0.mul_div_le (u-1) 2).
 pose proof (mark_order d r (u-1) i (u-1) ((u-1)/2) D C ltac:(lia) ltac:(lia) (le_n _) J) as M.
 change (valueAt d r (u-1) i<=rowPrice d r (u-1))%Z in M.
 pose proof (Old (u-1) ltac:(lia)). pose proof (proj2 (proj2 (wide_bounds _ A))).
 unfold valueAt in M. lia.
Qed.
Lemma next_pass d r u m b B :
 viable d r -> rapid d -> linedUp d -> u<=b -> intact d r u m ->
 (forall t,canKeep d r (u+t) (savedCount d r u m t)) ->
 walks (dP d) (rowIn d r b) [] (afterPasses d r u m b B) [] (afterPasses d r u m (S b) B).
Proof.
 intros V Rap Line J Initial Keep.
 assert (E:u+(b-u)=b) by lia.
 specialize (Keep (b-u)). rewrite E in Keep. destruct Keep as (M & Fit & F & Dig & Permit).
 assert (I:intact d r b (savedCount d r u m (b-u))).
 { destruct (b-u) as [|t] eqn:U.
   - replace b with u by lia. exact Initial.
   - cbn [savedCount]. replace b with (S (u+t)) by lia. exact (proj1 (proj2 (usable _ _ (u+t) V))). }
 assert (Old:kept d r b (savedCount d r u m (b-u)) (afterPasses d r u m b B) [] (rearAfter d r u m (b-u) B))
   by exact (conj I eq_refl).
 destruct (turn_kept _ _ _ _ _ _ _ V Rap Line Permit Old M Fit F Dig)
   as (Y & pre & T & post & Eq & Act & End).
 refine (walk_flat _ _ _ _ _ _ _ _ Eq _ Act).
 unfold afterPasses. replace (S b-u) with (S (b-u)) by lia.
 cbn [savedCount rearAfter]. rewrite E. exact (proj2 End).
Qed.
