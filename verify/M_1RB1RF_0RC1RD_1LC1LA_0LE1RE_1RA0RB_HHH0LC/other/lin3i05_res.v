From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_child lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e95_end lin3e98_real lin3e72_join lin3e96_ind lin3e137_end lin3e16_turn lin3e140_gap lin3e93_sweep lin3e456_mod lin3e196_train lin3e456_fit lin3e456_branch.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
