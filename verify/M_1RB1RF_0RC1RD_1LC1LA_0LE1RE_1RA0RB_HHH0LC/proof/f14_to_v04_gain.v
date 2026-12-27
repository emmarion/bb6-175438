(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e12_ret d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e115_to_e362_gate e17_to_f74_low e184_to_e227_upper
 e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e26_to_e485_digits e27_to_e28_merge e30_to_e40_chk e33_to_e115_p10 e39_to_e365_tight
 e39_to_w08_pow e713_to_e722_cap e714_to_x04_gap e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3f14_gap.
Import lin3e722_gap lin3e222_guard lin3e222_pair lin3e221_blocks lin3e221_full lin3e92_crossz lin3e92_inv lin3e35_wok lin3e35_kap lin3e38_sz
 lin3e38_lvk lin3e42_fast lin3e35_cst lin3e37_lean lin3e9_inv lin3e9_unit lin3e11_inv lin3e707_token lin3e93_sweep.
Lemma scale_four ka : (3<=ka)%nat -> (PK ka mod 4=0)%nat.
Proof.
 intro K. pose proof (lK_4 ka ltac:(lia)) as E.
 assert (O:(lK ka mod 2=1)%N).
 { assert (U:(4^N.of_nat ka=4*4^N.of_nat (ka-1))%N).
   { rewrite <-N.pow_succ_r'. f_equal. lia. }
   lia. }
 clear E. unfold PK,P0K. set (z:=lK ka) in *. clearbody z.
 replace z with (2*(z/2)+1)%N by (pose proof (N.div_mod z 2);lia).
 set (y:=(z/2)%N). replace (N.to_nat (23*(2*y+1)+4)) with (46*N.to_nat y+27)%nat by lia.
 replace (2*(46*N.to_nat y+27)+2)%nat with ((23*N.to_nat y+14)*4)%nat by lia.
 apply Nat.Div0.mod_mul.
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK.
Lemma gap_constant ka : (3<=ka)%nat ->
 let A:=4^Z.of_nat (PK ka) in let P:=Z.of_nat (PK ka) in
 256*(A*A)<=OGK ka-4-KKv ka-UKKv ka<=274*(A*A)+400*(P*A) /\
 (OGK ka-4-KKv ka-UKKv ka) mod 4=2.
Proof.
 intros K. cbv zeta.
 assert (R:RegA (PK ka)) by exact (regA_PL ka 0 K).
 pose proof (proj1 R) as U.
 pose proof (og_digit _ R (scale_four ka K)) as D.
 rewrite <-(OGf_eq _ R) in *.
 rewrite (UoP_K ka K),(KdP_K ka K),(KR_R _ U) in *. unfold OGf,PEf,KRf,Cwf,cKf,Lz in *.
 pose proof (L_A _ U) as L. pose proof (A_big _ U) as B.
 assert (P1:(5<=PK ka)%nat) by (pose proof (proj1 (large_scale ka K));unfold PK;(clear - B H;lia)).
 pose proof (p4_lin (PK ka) P1) as Lin.
 assert (E1:4*4^Z.of_nat (2*S (PK ka)-3)=4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka)).
 { rewrite <-Z.pow_add_r by (clear - P1;lia). change 4 with (4^1) at 1.
   rewrite <-Z.pow_add_r by lia. f_equal. clear - B P1;lia. }
 assert (E2:16^Z.of_nat (S (PK ka))=16*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))).
 { change 16 with (4^2) at 1. rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (clear - P1;lia).
   change 16 with (4^2). rewrite <-Z.pow_add_r by (clear - B P1;lia). f_equal. lia. }
 assert (E3:4^Z.of_nat (S (PK ka))=4*4^Z.of_nat (PK ka)) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 rewrite E2,E3 in *.
 replace (Z.of_nat (2*S (PK ka)+2)) with (2*Z.of_nat (PK ka)+4) in * by (clear;lia).
 set (Q:=4^Z.of_nat (2*S (PK ka)-3)) in *.
 set (A:=4^Z.of_nat (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *.
 set (L0:=Z.of_N (lin3b1_jump.LpN (PK ka))) in *.
 assert (P0:0<=P) by (unfold P;lia).
 clearbody Q A P L0. clear R U P1.
 match type of D with (?e mod 4=2)=>set (ee:=e) in * end.
 split;[|clear -D;lia]. clear D. unfold ee. clear ee.
 assert (PA:0<=P*A) by nia.
 assert (PA2:100*(P*A)<=A*A) by nia.
 assert (AB:1000000*A<=A*A) by (clear - B E1 E3 L Lin P0 PA;nia).
 assert (AL:A*L0*3=4*(A*A)-A) by nia.
 assert (X:A*(24*L0-9*P-4+(-12*L0-3*P-16))=12*(A*L0)-12*(P*A)-20*A) by ring.
 rewrite X.
 set (AA:=A*A) in *. set (PAv:=P*A) in *. set (AL0:=A*L0) in *.
 clearbody AA PAv AL0.
 pose proof (Z.div_mod (8*(16*AA)-30*(4*A)-8) 15 ltac:(lia)) as Dv.
 pose proof (Z.mod_pos_bound (8*(16*AA)-30*(4*A)-8) 15 ltac:(lia)) as Mb.
 set (c:=(8*(16*AA)-30*(4*A)-8)/15) in *.
 set (m:=(8*(16*AA)-30*(4*A)-8) mod 15) in *. clearbody c m.
 lia.
Qed.
Theorem cycle_band ka i t :
 (3<=ka)%nat -> mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 let g:=Z.of_nat (produced ka i t) in let A:=p4 (PK ka) in
 256*(A*A)<=g<=2048*(A*A) /\ g mod 4=3.
Proof.
 intros K ((V & C) & Vh & _) (U & D). cbv zeta.
 pose proof (computed_gap ka i t K (conj V C) (conj U D)) as W. unfold cycleGap in W.
 change (valOK ka (i+2) (S (2+t))) in V.
 destruct (remT_range ka K (i+2) (S (2+t)) (Nat.le_trans 2 (2+t) (S (2+t)) ltac:(lia) ltac:(lia))
   ltac:(unfold expOK,valOK in *;lia) C) as (A1 & A2).
 destruct (remT_range ka K (i+4) (2+S t) ltac:(clear - A2;lia)
   ltac:(unfold expOK,valOK in *;(clear - A2 V;lia)) D) as (B1 & B2).
 change (2+S t)%nat with (S (2+t)) in *.
 pose proof (remT_resH ka K (i+2) (S (2+t)) ltac:(lia) Vh) as Rs.
 pose proof (clK_m4 ka K) as Cm.
 assert (X1:remT ka (i+2) (S (2+t)) mod 4=1).
 { pose proof (Z.div_mod (remT ka (i+2) (S (2+t))) (mZ (hK ka)) ltac:(pose proof (mZ_pos (hK ka));lia)) as Dm.
   rewrite Rs in Dm. unfold mZ in Dm. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in Dm by (clear - A2 B2;lia).
   clear - Cm Dm. clear - Cm Dm;lia. }
 destruct (gap_constant ka K) as ((G1 & G2) & G3).
 pose proof (AP_top (PK ka) ltac:(unfold PK;(clear - A1 A2 B2 Cm Rs;lia))) as T.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in T,A2,B2 by (clear - A2 B2;lia).
 pose proof (p4_lin (PK ka) ltac:(pose proof (proj1 (large_scale ka K));unfold PK;(clear - A2 B2 H;lia))) as Lin.
 rewrite W. rewrite p4_eq.
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) by (unfold c;ring).
 unfold RloN in *.
 set (A:=4^Z.of_nat (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *.
 assert (P0:5<=P) by (pose proof (proj1 (large_scale ka K));unfold P,PK;lia).
 clearbody A P x y c. clear W Rs Cm V C U D Vh.
 split;[|clear - X1 G3;lia].
 assert (A0:500<=A) by lia.
 assert (Ax:109*A<=A*x<=A*(8*A)) by (clear - A0 A1 A2 T;nia).
 assert (PA:0<=P*A) by (clear - A0 P0;nia).
 assert (PA2:100*(P*A)<=A*A) by (clear - A0 P0 Lin;nia).
 assert (AB:100*A<=A*A) by (clear - A0;nia).
 set (AA:=A*A) in *. set (PAv:=P*A) in *. set (Axv:=A*x) in *.
 replace (A*(8*A)) with (8*AA) in Ax by (unfold AA;ring).
 clearbody AA PAv Axv. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK.
End lin3f14_gap.

Module lin3v04_gain.
Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_merge lin3e35_kap lin3e38_sz lin3e38_lvl lin3e39_sz lin3e42_fast lin3e223_place
 lin3e722_cap lin3e722_gap lin3e105_skel lin3e92_inv lin3e92_crossz lin3e35_wok lin3f14_gap lin3e83_law lin3e220_merge lin3e220_choice lin3e701_range
 lin3e93_sweep.
Local Opaque p4.
Theorem gain_res k i t :
 (3<=k)%nat -> valOKh k i (2+t) -> capK k<=tokJ k i (2+t) ->
 let g:=N.of_nat (countM k i (2+t)+3) in
 rN g=3%nat /\ Z.of_N g=gainM k i (2+t) /\
 (15*deficit k i (2+t)<=352*4^Z.of_nat (PK k) -> Z.of_N g<=64*p4 (upperP k)).
Proof.
 intros K Vh C g.
 destruct (remT_range k K i (2+t) ltac:(lia) (valOKh_exp k K _ _ Vh) C) as (A1 & _).
 pose proof (remT_resH k K i (2+t) ltac:(lia) Vh) as Rs.
 pose proof (clK_m4 k K) as Cm.
 unfold deficit. set (x:=remT k i (2+t)) in *.
 assert (X0:0<=x) by lia.
 assert (X4:x mod 4=1).
 { pose proof (Z.div_mod x (mZ (hK k)) ltac:(pose proof (mZ_pos (hK k));lia)) as Dm.
   rewrite Rs in Dm. unfold mZ in Dm. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in Dm by lia.
   clear - Cm Dm. lia. }
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M.
 pose proof (proj1 R) as L. pose proof (A_big _ L) as A.
 pose proof (OGPE_R _ L) as OP. pose proof (og_full _ R) as OG. cbv zeta in OG.
 assert (Pd:PEc (S (PK k)) (KR (PK k)) true mod 4=0) by (rewrite <-(PEf_eq _ R);unfold PEf;(clear - A1 Cm Rs x;lia)).
 assert (Md:exists w,Z.of_nat (PK k)=4*w).
 { apply Nat.mod_divide in M;[|lia]. destruct M as [w E]. exists (Z.of_nat w). clear - A1 Cm E Rs x;lia. }
 pose proof (paid_space (PK k) ltac:(destruct L;(clear - H;lia))) as Sp. rewrite p4_eq in Sp.
 change (Pnx (PK k)) with (upperP k) in Sp.
 assert (Eg:Z.of_N g=gainM k i (2+t)).
 { unfold g,countM,gainM. fold x.
   assert (0<=4^Z.of_nat (PK k)*x) by (apply Z.mul_nonneg_nonneg;(clear - A X0 x;lia)).
   assert (0<=4^Z.of_nat (PK k)*4^Z.of_nat (PK k)) by (apply Z.mul_nonneg_nonneg;(clear - A;lia)). lia. }
 split;[|split;[exact Eg|]].
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
   rewrite Eg. unfold gainM. fold x. change (Z.of_nat 3) with 3.
   destruct Md as [w Md].
   set (E:=PEc (S (PK k)) (KR (PK k)) true) in *. set (Av:=4^Z.of_nat (PK k)) in *.
   set (L0:=Z.of_N (LpN (PK k))) in *. set (O:=OGc (S (PK k)) (KR (PK k)) true) in *.
   pose proof (Z.div_mod E 4 ltac:(clear;lia)) as D1. pose proof (Z.div_mod x 4 ltac:(lia)) as D2.
   rewrite Pd in D1. rewrite X4 in D2.
   replace ((128*Av+1)*x+O) with (3+(32*(Av*x)+x/4+E/4+2*L0+11*w+10)*4) by (clear - Av D1 E L0 Md O OP X0 X4 x;lia).
   rewrite Z.mod_add by lia. reflexivity.
 - intro Hd. rewrite Eg. unfold gainM. fold x.
   set (Av:=4^Z.of_nat (PK k)) in *. set (O:=OGc (S (PK k)) (KR (PK k)) true) in *.
   assert (H1:Av*(15*(4*x))<=Av*(352*Av)) by (apply Z.mul_le_mono_nonneg_l;(clear - A Av Cm Hd Rs X4 x;lia)).
   assert (H2:x<=Av*Av) by nia.
   clear - A Av H1 H2 O OG Sp x;lia.
Qed.
End lin3v04_gain.
