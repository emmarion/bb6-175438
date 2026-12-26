From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_child lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e95_end lin3e98_real lin3e72_join lin3e96_ind lin3e137_end lin3e16_turn.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Lemma charge P c k h x :
 Z.of_nat P=31399 -> k=219805 -> h=282587 ->
 (exists j,c=8*j+7) -> (exists j,x=8*j+7) ->
 exists v,L30 P c h k x=120*v+30.
Proof.
 intros HP -> -> (u & ->) (v & ->).
 unfold L30,PO30,CD15. rewrite HP.
 destruct (scale_res P) as ((a & A) & (b & B) & (d & D)).
 rewrite D. set (F:=FF P) in *.
 set (U:=87*(8*v+7)+6*(8*u+7)-2*219805+282587-4).
 replace (30*F*U) with (120*(a*U)) by (rewrite A;ring).
 replace (20*F) with (80+120*b) by (rewrite B;ring).
 exists (44*d-2*(31399+3)*(F+1)-a*U+57*v+3*u+b+31399-15633). ring.
Qed.
Lemma last_res m :
 let ka := (S m+2)%nat in
 let P:=P0K ka in let k:=kcK ka in
 Z.of_nat P=31399 -> Z.of_N (lK ka)=1365 -> k=219805 ->
 exists v,L30 P (c1Z P (dK ka) k) (kpZ P k) k
   (Z.of_nat (rk P (dK ka) (G0K ka) (nnL m-1)))=120*v+30.
Proof.
 intros ka P k EP EL EK.
 pose proof (memo_seq_closed m) as (_ & N & L & _).
 destruct (fitsL m) as [[_ HF] H4]. fold ka in HF.
 assert (K:(3<=ka)%nat) by (unfold ka;lia).
 assert (Ft:fitsK ka (nnL m-1)) by (split;lia).
 destruct (last_chunk_nums ka _ K Ft) as [H _].
 cbv zeta in H. fold P k in H.
 destruct (GK_mod4 (S m) (seqL m) (i0K ka+(nnL m-1)) ltac:(lia) N L) as [z Z0].
 fold ka in Z0. rewrite Z0 in H.
 apply charge;[exact EP|exact EK|unfold kpZ;lia| |].
 - unfold P. rewrite (lin3e35_hcr.c1Z_K ka K). fold P.
   unfold PbK. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. fold P.
   exists (5*2^Z.of_nat P + ((1010*1365+326-5*(2*31399+2+219805)-7)/8)). lia.
 - set (x:=Z.of_nat (rk P (dK ka) (G0K ka) (nnL m-1))) in *.
   exists ((x-7)/8). lia.
Qed.
