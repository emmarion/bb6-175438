(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle e101_to_i18_meter e107_to_e472_return e111_conv_to_int e17_to_e54_endl e21_to_e196_balance
 e35_to_e702_origin e56_to_e84_odd e74_to_e96_ind e77_to_e98_inst e98_to_e106_ev.
From L3 Require lin3e456_mar.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e456_fit.
Import lin3e196_num lin3e196_train lin3e123_tg lin3e111_marg lin3e456_mar lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition residue m b := bres (sweptI m b).
Lemma small_res m b : (residue m b<4)%nat.
Proof. destruct (bres_spec (sweptI m b)) as (_ & _ & H). exact H. Qed.
Theorem start_margin m b : Nat.odd m=true ->
 fitsT (sweptC m b) ((KV,1%nat,sweep_size m,residue m b),1000000000).
Proof.
 intro H. split.
 - split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
   left. exact (conj (small_res m b) eq_refl).
 - exists (4*scale m^3).
   pose proof (swept_margin m b H) as A. pose proof (sweep_volume m) as E.
   unfold sweptC. fold (sweep_size m). split.
   + cbn [Mg]. split;[lia|]. lia.
   + cbn [zl]. change UU with 4294967296. lia.
Qed.
End lin3e456_fit.

Module lin3e456_mod.
Import lin3e16_child lin3e16_turn.
Local Open Scope Z_scope.
Lemma scale_res n :
 let F:=FF n in
 (exists a,F=4*a) /\ (exists b,F=4+6*b) /\ (exists c,F^2=16+120*c).
Proof.
 unfold FF. induction n as [|n IH]; cbv zeta in *.
 - split;[exists 4;reflexivity|]. split;[exists 2|exists 2];reflexivity.
 - destruct IH as ((a & A) & (b & B) & (c & C)).
   rewrite Nat.add_succ_l,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   split;[eexists;reflexivity|]. split;[exists (2+4*b);lia|].
   exists (2+16*c). rewrite Z.pow_mul_l,C. ring.
Qed.
End lin3e456_mod.

Module lin3e456_branch.
Import lin3k_phi lin3e82_step lin3e140_dth lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma need_res m b : exists y,needL m b=4*y.
Proof.
 unfold needL. destruct (Ew_4 (ZL m b)) as [x X].
 rewrite X,p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia.
 exists (x+(1-Z.of_nat (hL m))*4^Z.of_nat (qS m)+2*Z.of_nat (Lp (qS m-1))+2). ring.
Qed.
Local Open Scope nat_scope.
End lin3e456_branch.

Module lin3i05_res.
Import lin3e16_child lin3e35_kap lin3e72_ind lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e95_end lin3e98_real lin3e72_join lin3e96_ind
 lin3e137_end lin3e16_turn lin3e140_gap lin3e93_sweep lin3e456_mod lin3e196_train lin3e456_fit lin3e456_branch.
Local Open Scope Z_scope.
Lemma charge_gen P c k x :
 (exists j,c=8*j+3*k) -> (exists j,x=8*j+3*k) ->
 exists v,L30 P c (3*k-12*Z.of_nat (S P)-28) k x=120*v+30.
Proof.
 intros (u & ->) (v & ->). unfold L30,PO30,CD15.
 destruct (scale_res P) as ((a & A) & (b & B) & (d & D)).
 rewrite D. set (F:=FF P) in *.
 replace (Z.of_nat (S P)) with (Z.of_nat P+1) by lia. set (p:=Z.of_nat P).
 set (U:=87*(8*v+3*k)+6*(8*u+3*k)-2*k+(3*k-12*(p+1)-28)-4).
 replace (30*F*U) with (120*(a*U)) by (rewrite A;ring).
 replace (20*F) with (80+120*b) by (rewrite B;ring).
 exists (20+22*k+57*v+3*u+4*p+44*d+b-2*(p+3)*(F+1)-a*U). ring.
Qed.
Lemma last_res_gen m :
 let ka := (S m+2)%nat in
 let P:=P0K ka in let k:=kcK ka in
 exists v,L30 P (c1Z P (dK ka) k) (kpZ P k) k
   (Z.of_nat (rk P (dK ka) (G0K ka) (nnL m-1)))=120*v+30.
Proof.
 intros ka P k.
 pose proof (memo_seq_closed m) as (_ & N & L & _).
 destruct (fitsL m) as [[_ HF] H4]. fold ka in HF.
 assert (K:(3<=ka)%nat) by (unfold ka;lia).
 assert (Ft:fitsK ka (nnL m-1)) by (split;lia).
 destruct (last_chunk_nums ka _ K Ft) as [H _].
 cbv zeta in H. fold P k in H.
 destruct (GK_mod4 (S m) (seqL m) (i0K ka+(nnL m-1)) ltac:(lia) N L) as [z Z0].
 fold ka in Z0. rewrite Z0 in H.
 pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)) as EL.
 assert (EP:Z.of_nat P=23*Z.of_N (lK ka)+4) by (unfold P,P0K;lia).
 assert (E16:exists X,4^Z.of_nat ka=16*X).
 { exists (4^Z.of_nat (ka-2)). replace (Z.of_nat ka) with (2+Z.of_nat (ka-2)) at 1 by lia.
   rewrite Z.pow_add_r by lia. reflexivity. }
 destruct E16 as (X & E16). rewrite E16 in EL.
 set (l:=Z.of_N (lK ka)) in *.
 assert (El:exists a,l=8*a+5) by (exists ((l-5)/8);lia).
 destruct El as (a & El).
 unfold kpZ. apply charge_gen.
 - unfold P. rewrite (lin3e35_hcr.c1Z_K ka K). fold P l.
   unfold PbK. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. fold P.
   exists (5*2^Z.of_nat P+(1010*l+326-10*Z.of_nat P-10)/8-k). lia.
 - set (x:=Z.of_nat (rk P (dK ka) (G0K ka) (nnL m-1))) in *.
   exists ((x-3*k)/8). lia.
Qed.
Theorem residue_one m b : residue m b=1%nat.
Proof.
 destruct (last_res_gen m) as (v & E).
 destruct (need_res m b) as (y & Y).
 unfold residue,bres,sweptI,gd2L. cbv zeta in E |- *. rewrite E,Y.
 replace ((120*v+30)/30) with (4*v+1) by lia.
 match goal with |- context[64*?tt+152-_] => set (t:=tt) end. replace ((-(64*t+152-(4*v+1-4*y))) mod 4) with 1 by lia.
 reflexivity.
Qed.
End lin3i05_res.
