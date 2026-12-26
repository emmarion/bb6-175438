From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e39_link lin3e41_tow lin3e42_fast lin3e523_paid lin3e524_update lin3e530_ledger lin3e549_field lin3e549_weight lin3e549_error lin3e566_weight lin3e570_row lin3e572_step lin3e630_seed lin3e634_seed lin3e635_phase lin3e584_plan lin3e584_row lin3e780_size lin3e781_price.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque next_input childWeight.
Lemma first_child d r :
 RegA (dP d) -> fourFund d r 1 -> fourFund d r 5 ->
 sendNext d (next_input d r 1)=nextBase d r.
Proof.
 intros R B F.
 pose proof (proj1 (proj2 (proj1 (proj1 (proj1 F 5%nat ltac:(lia)))))) as L.
 assert (E:upMass d (sendNext d (next_input d r 1))=
           childWeight (dP d) (dlam d) (vL (dlam d) (dkap d) r)).
 { unfold upMass,sendNext. rewrite vL_scG. fold (upMass d).
   rewrite (first_weight d r R B F).
   unfold anchor,cycleCore,passAt,inputAt.
   change (5-1)%nat with 4%nat. change (5/2-1)%nat with 1%nat.
   rewrite exit_mass,scaled_mass by (try exact L;cbn;lia).
   change (Z.of_nat 1) with 1. change (Z.of_nat (4-1)) with 3.
   rewrite Z.pow_1_r. reflexivity. }
 pose proof (lamNext_ge _ L).
 unfold nextBase,childStart. rewrite <-E.
 unfold upMass,vL. rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
Local Open Scope nat_scope.
Theorem predecessor k z :
 let f:=profile k (S z) in let X:=next_input (profile k z) (amount k z) 1 in
 7<=k -> z+6<=k ->
 rowIn f X 1=amount k (S z) /\
 forall j,rowIn f X (S j)=rowIn f (amount k (S z)) j.
Proof.
 intros f X K Z0.
 assert (E:rowIn f X 1=amount k (S z)).
 { destruct (first_blocks k z K Z0) as [B F].
   destruct (profile_next k z) as [_ [L T]].
   unfold rowIn,f. rewrite L,T.
   exact (first_child (profile k z) (amount k z) (regA_PL k (S (S (rowIndex z))) ltac:(lia)) B F). }
 split;[exact E|]. induction j as [|j IH];[exact E|].
 exact (f_equal (scG (dlam f) (dkap f)) IH).
Qed.
