From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e20_zone lin3e549_error lin3e549_weight lin3e566_stream lin3e566_core lin3e570_row lin3e570_slots lin3e570_block lin3e768_charge lin3e768_proj lin3e771_charge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem sent_floor d r h :
 let l:=dlam d in let k:=dkap d in let P:=dP d in
 let u:=localDate (S h) in let x:=rowPrice d r (u+3) in
 16<=l -> 0<=k ->
 rowReady d r h -> 4^Z.of_nat P<=8*x ->
 let Q:=Pnx P in let a:=sentAt d r u (rowGap d r h) in
 7*(lamNext l-1)*4^Z.of_nat Q<=16*vL (lamNext l) (kapLv l k P) a.
Proof.
 intros l k P u x L K H X. cbv zeta.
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
 pose proof (floor_charge P l k x _ L K Pos X M) as U.
 pose proof (row_mass d r h H) as W. unfold projected,upMass in W. fold l k P in W.
 rewrite <-W in U. assert (E:sentAt d r u (rowGap d r h)=rowSend d r h).
 { unfold u,rowSend. exact (sent_gap d r (S h) _ L0). }
 rewrite E. exact U.
Qed.
