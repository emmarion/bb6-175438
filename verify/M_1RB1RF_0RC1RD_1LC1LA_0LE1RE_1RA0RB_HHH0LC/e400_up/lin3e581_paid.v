From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e41_tow lin3e570_row lin3e573_land lin3e570_slots lin3e570_block lin3e579_speed lin3e267_class lin3e35_kap lin3e271_full lin3e579_sync lin3e38_lvl lin3e272_residue lin3e267_law lin3e580_sound lin3e581_range lin3e581_gate.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition accepts P (x:Z) :=
 exists a j t, allGate (2*S P+2) a j t (Z.to_N x mod 4^N.of_nat (S j))=true.
Theorem paid_hit k i cl h a b w r u :
 let d:=descriptor k i cl h a b w in let j:=childH k i in
 6<=k -> 2<=i -> 2*S j<=PbK k -> j<=PL k 2 -> LvD d ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 (0<=hitAt d r u)%Z ->
 S j<=speed (S i)*(S u-S u/2) ->
 allGate (2*S (dP d)+2) j j 0 (Z.to_N (hitAt d r u) mod 4^N.of_nat (S j))=true.
Proof.
 intros d j K I0 H J D F G X A.
 assert (L:forall v,S u<=v -> (rowPrice d r v mod mZ j=residue k j i)%Z).
 { intros v V. unfold residue. apply (at_width k i cl h a b w r v (v/2) j ltac:(lia) H D).
   - pose proof (Nat.Div0.mul_div_le v 2);lia.
   - eapply Nat.le_trans;[exact A|]. apply Nat.mul_le_mono_l.
     pose proof (Nat.div_mod (S u) 2 ltac:(lia)).
     pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le v 2). lia. }
 assert (E:(hitAt d r u mod mZ j=bill k i mod mZ j)%Z).
 { unfold hitAt,feeAt.
   rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
   exact (collision_residue k i j _ _ _ ltac:(lia) H J (L _ (le_n _)) (L (S (S u)) ltac:(lia))). }
 assert (Y:(Z.to_N (bill k i mod mZ j)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact X;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite <-Y. exact (bill_gate k i K I0).
Qed.
