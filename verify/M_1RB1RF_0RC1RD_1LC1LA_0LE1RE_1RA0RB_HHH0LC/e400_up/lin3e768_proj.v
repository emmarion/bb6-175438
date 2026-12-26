From L3 Require lin3e38_sz.
From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e27_geo lin3e39_link lin3e39_inst lin3e41_tow lin3e20_zone lin3e227_upper lin3e302_pure lin3e549_error lin3e549_weight lin3e566_stream lin3e566_core lin3e570_row lin3e570_slots lin3e570_block lin3e768_charge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last_mass l k x :
 vL l k (rdG l k (T4G l k x))=lastFactor l*vL l k x.
Proof.
 unfold lastFactor,rdG,T4G,rcG,reG,scG,vL,lamNext,muL. ring.
Qed.
Lemma charge_transfer d a b :
 let l:=dlam d in let k:=dkap d in let P:=dP d in
 16<=lamNext l -> kapLv l k P<=lamNext l*4^Z.of_nat (Pnx P) ->
 lin3e38_sz.RegSz (Pnx P) ->
 upMass d a=projected d b ->
 14*(lamNext l-1)*4^Z.of_nat (Pnx P)<=factor P l*vL l k b ->
 tollL (Pnx P)<=a.
Proof.
 intros l k P N A Size E X. apply (enough_charge _ _ _ a Size N A).
 unfold projected in E. fold l k P in E. rewrite <-E in X. exact X.
Qed.
Theorem child_toll d r h :
 let l:=dlam d in let k:=dkap d in let P:=dP d in
 let u:=localDate (S h) in let x:=rowPrice d r (u+3) in
 16<=l -> 0<=k -> kapLv l k P<=lamNext l*4^Z.of_nat (Pnx P) ->
 rowReady d r h -> 4*4^Z.of_nat P<=x ->
 tollL (Pnx P)<=sentAt d r u (rowGap d r h).
Proof.
 intros l k P u x L K A H X.
 assert (L0:2<=dlam d) by (fold l;lia).
 assert (N:16<=lamNext l) by (unfold lamNext,muL;nia).
 assert (M:vL l k x=lastFactor l*vL l k (rowCore d r h)).
 { unfold x,u. rewrite (proj2 (proj2 (proj2 (row_diagonal d r (S h) L0)))),step_core by exact L0.
   apply last_mass. }
 assert (Pos:0<=vL l k (rowCore d r h)).
 { assert (T:0<lastFactor l).
   { unfold lastFactor. apply Z.mul_pos_pos;[lia|]. apply Z.mul_pos_pos;[lia|].
     apply Z.pow_pos_nonneg;unfold muL;lia. }
   apply (proj2 (Z.mul_le_mono_pos_l _ _ _ T)). rewrite Z.mul_0_r,<-M.
   pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
   unfold vL. nia. }
 pose proof (charge_transfer d (rowSend d r h) (rowCore d r h)
    N A (proj2 (proj2 (proj1 (proj2 H)))) (row_mass d r h H)
    (carry_charge P l k x _ L K Pos X M)) as Z0.
 assert (E:sentAt d r u (rowGap d r h)=rowSend d r h).
 { unfold u,rowSend. exact (sent_gap d r (S h) _ L0). }
 rewrite E. exact Z0.
Qed.
