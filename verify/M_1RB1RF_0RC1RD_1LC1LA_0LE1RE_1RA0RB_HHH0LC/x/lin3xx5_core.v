From Coq Require Import Arith ZArith Lia.
From L3 Require lin3xw6b_cover lin3xw6b_core lin3e83_law lin3e699_pin lin3e699_guard lin3e92_crossz lin3e123_tg lin3e93_sweep lin3e774_residue lin3e35_kap lin3e707_train lin3xs8_ladder lin3xv3_price lin3e775_walk lin3xw2_room lin3ya5_price.
From L3 Require Import lin3b1_jump lin3xx5_rest lin3xx5_far lin3xx5_room lin3xx5_lift.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation pK := lin3e83_law.pK.
Local Notation measured := lin3e699_pin.measured.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation scale := lin3e774_residue.scale.
Local Notation PK := lin3e35_kap.PK.
Local Notation P0K := lin3e35_kap.P0K.
Local Notation N4 := (1021*256*1021).
(* lin3xx5_core: THE EXACT GAP DECIDES THE SHORT WORD.  a = 2^pK, X = 4^PK = 16 a^4, m = the pair's amount = 2^s o (o odd), Y6 = N4 m, c the merge's deficit, w the gap.
   exact_core : from the closed forms (lin3xx5_rest.produced_form, the deficit's form) and 2^(2 pK / 5) <= 2^s, 5 Y6 < 2^pK:
                lin3xx5_lift.exactOK: the side band of lin3ya5, or the word is paid (billN), or the word lies on a rung with margin rungMarg (rungNx).
                d = need - rest: |d| >= X (lin3xx5_far.far_zero), and d stays (4 2^s - 3|S| - 60 c)/180 away from every cut c L_w (far_cut).
   exp_poly, meas_form (measured = 1479 cqK 1021^(2q+7) 2^(82+16q)), odd_o, v_band: the numbers for the instances.  No level cap. *)
(* exponential beats the eighth power *)
Lemma exp_poly n : 640<=n -> 2^38*n^8<=2^(2*n/5).
Proof.
 intro N. set (x:=Z.to_nat (n/10)).
 assert (Xe:Z.of_nat x=n/10) by (unfold x;rewrite Z2Nat.id;[reflexivity|apply Z.div_pos;lia]).
 pose proof (Z.div_mod n 10 ltac:(lia)) as D. pose proof (Z.mod_pos_bound n 10 ltac:(lia)) as Mb.
 assert (X64:(64<=x)%nat) by lia.
 pose proof (lin3e123_tg.pow4_grow x X64) as G. rewrite lin3e93_sweep.p4_eq in G. change (2^43) with 8796093022208 in G.
 assert (E4:4^Z.of_nat x*4^Z.of_nat x=2^(4*Z.of_nat x)).
 { rewrite <-Z.pow_add_r by lia. change 4 with (2^2) at 1 2. rewrite <-Z.pow_mul_r by lia. f_equal. lia. }
 assert (M:2^(4*Z.of_nat x)<=2^(2*n/5)) by (apply Z.pow_le_mono_r;[lia|];apply Z.div_le_lower_bound;lia).
 set (y:=Z.of_nat x+2) in *.
 assert (Y0:0<=y^4) by (apply Z.pow_nonneg;lia).
 assert (Sq:(8796093022208*y^4)*(8796093022208*y^4)<=(2*4^Z.of_nat x)*(2*4^Z.of_nat x)) by (apply Z.mul_le_mono_nonneg;lia).
 assert (Ny:n<=10*y) by lia.
 assert (N8:n^8<=(10*y)^8) by (apply Z.pow_le_mono_l;lia).
 replace ((10*y)^8) with (100000000*(y^4*y^4)) in N8 by ring.
 replace ((8796093022208*y^4)*(8796093022208*y^4)) with (77371252455336267181195264*(y^4*y^4)) in Sq by ring.
 replace ((2*4^Z.of_nat x)*(2*4^Z.of_nat x)) with (4*(4^Z.of_nat x*4^Z.of_nat x)) in Sq by ring. rewrite E4 in Sq.
 change (2^38) with 274877906944. lia.
Qed.
(* the measured amount, 2-adically *)
Lemma meas_form k q : let x:=Z.of_nat q in measured k q=(1479*lin3e83_law.cqK k*1021^(2*x+7))*2^(82+16*x).
Proof.
 intro x. unfold lin3e699_pin.measured,lin3e83_law.Yq. rewrite lin3e83_law.p2_pow. fold x.
 change (Z.of_nat (5-2)) with 3. change (4*Z.of_nat 20-6-8*3) with 50.
 change lin3e27_geo.lam2 with (2^16*1021^2).
 replace (Z.of_nat (q+2)) with (x+2) by (unfold x;rewrite Nat2Z.inj_add;reflexivity).
 rewrite Z.pow_mul_l,<-!Z.pow_mul_r by lia.
 replace (2*x+7) with (2*(x+2)+3) by ring. replace (82+16*x) with (16*(x+2)+50) by ring.
 rewrite (Z.pow_add_r 1021 (2*(x+2)) 3) by lia. rewrite (Z.pow_add_r 2 (16*(x+2)) 50) by lia. ring.
Qed.
Lemma odd_o k e : 0<e -> Z.odd (1479*lin3e83_law.cqK k*1021^e)=true.
Proof.
 intro E. rewrite !Z.odd_mul. rewrite Z.odd_pow by lia.
 unfold lin3e83_law.cqK,lin3e83_law.uK. destruct k as [|k].
 - reflexivity.
 - replace (4^Z.of_nat (S k)) with (2*(2*4^Z.of_nat k)) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
   replace (87+30*(2*(2*4^Z.of_nat k))) with (1+2*(43+60*4^Z.of_nat k)) by ring. rewrite Z.odd_add_mul_2. reflexivity.
Qed.
(* the band 2^pK <= 7 Y6 bounds the 2-adic valuation from below *)
Lemma v_band k x v : (3<=k)%nat -> 0<=x -> v=90+16*x -> 2^pK k<=7*((1479*lin3e83_law.cqK k*1021^(2*x+9))*2^v) -> pK k<=109+2*Z.of_nat k+20*x+v.
Proof.
 intros K X0 Ev M.
 assert (B1:lin3e83_law.cqK k<=2^(2*Z.of_nat k+5)).
 { unfold lin3e83_law.cqK,lin3e83_law.uK. rewrite Z.pow_add_r by lia. change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   assert (2^6<=2^(2*Z.of_nat k)) by (apply Z.pow_le_mono_r;lia). change (2^5) with 32. change (2^6) with 64 in H. lia. }
 assert (B2:1021^(2*x+9)<=2^(20*x+90)).
 { replace (20*x+90) with (10*(2*x+9)) by ring. rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. }
 assert (P1:0<1021^(2*x+9)) by (apply Z.pow_pos_nonneg;lia).
 assert (P2:0<lin3e83_law.cqK k) by (unfold lin3e83_law.cqK,lin3e83_law.uK;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 assert (P3:0<2^v) by (apply Z.pow_pos_nonneg;lia).
 assert (B3:7*((1479*lin3e83_law.cqK k*1021^(2*x+9))*2^v)<=2^14*2^(2*Z.of_nat k+5)*2^(20*x+90)*2^v).
 { pose proof (lin3xw6b_core.mle (lin3e83_law.cqK k) (2^(2*Z.of_nat k+5)) (1021^(2*x+9)) ltac:(lia) B1).
   pose proof (lin3xw6b_core.mle (1021^(2*x+9)) (2^(20*x+90)) (2^(2*Z.of_nat k+5)) ltac:(apply Z.pow_nonneg;lia) B2).
   assert (0<=2^(2*Z.of_nat k+5)*2^(20*x+90)) by (apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
   assert (7*(1479*lin3e83_law.cqK k*1021^(2*x+9))<=2^14*2^(2*Z.of_nat k+5)*2^(20*x+90)) by (change (2^14) with 16384;lia).
   replace (7*((1479*lin3e83_law.cqK k*1021^(2*x+9))*2^v)) with ((7*(1479*lin3e83_law.cqK k*1021^(2*x+9)))*2^v) by ring.
   apply lin3xw6b_core.mle;lia. }
 rewrite <-!Z.pow_add_r in B3 by lia.
 assert (2^pK k<=2^(14+(2*Z.of_nat k+5)+(20*x+90)+v)) by lia.
 apply Z.pow_le_mono_r_iff in H;[lia|lia|lia].
Qed.
Lemma X_a ka : scale (PK ka)=16*(2^pK ka*2^pK ka*2^pK ka*2^pK ka).
Proof.
 unfold lin3e774_residue.scale. change 16 with (2^4). change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
 assert (0<=pK ka) by (unfold lin3e83_law.pK;lia). rewrite <-!Z.pow_add_r by lia. f_equal. unfold PK,lin3e83_law.pK. lia.
Qed.
Lemma p0_a ka : p4 (P0K ka)=2^pK ka*2^pK ka.
Proof. rewrite lin3e93_sweep.p4_eq. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by (unfold lin3e83_law.pK;lia). f_equal. unfold lin3e83_law.pK. lia. Qed.
Lemma marg_poly ka : 16<=pK ka -> rungMarg ka<=2^31*pK ka^8.
Proof.
 intro H. unfold rungMarg,lin3e707_train.ceiling. assert (E:Z.of_nat ((4*P0K ka+16)^2)=(4*pK ka+16)^2) by (unfold lin3e83_law.pK;rewrite Nat2Z.inj_pow;f_equal;lia).
 rewrite E. assert (B:(4*pK ka+16)^2+2<=32*pK ka^2) by nia.
 assert (B4:((4*pK ka+16)^2+2)^4<=(32*pK ka^2)^4) by (apply Z.pow_le_mono_l;nia).
 replace ((32*pK ka^2)^4) with (1048576*pK ka^8) in B4 by ring. lia.
Qed.
Theorem exact_core ka b c (w:nat) m s o : (7<=ka)%nat -> let a:=2^pK ka in let X:=scale (PK ka) in
 60*Z.of_nat w=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(lin3e83_law.uK ka*X)-2400*a-6400*lin3e83_law.uK ka-1164 ->
 15*c=Bp a*(N4*m)-480*a-1280*lin3e83_law.uK ka-292 ->
 352*X<15*c<=480*X -> 4096*(X*X)<=15*Z.of_nat w ->
 m=2^s*o -> Z.odd o=true -> 0<=s -> 2*pK ka/5<=s -> 0<=m -> 5*(N4*m)<a ->
 exactOK ka b c w.
Proof.
 intros K a X Hw Hc (Lo & Hi) Wl Hm Od S0 Sv M0 Hsz.
 assert (HX:X=16*(a*a*a*a)) by apply X_a. pose proof (p0_a ka) as P0. fold a in P0.
 assert (Pe:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,lin3e83_law.pK;lia).
 pose proof (lin3e92_crossz.uK_l ka ltac:(lia)) as U1. pose proof (lin3e92_crossz.pK_l ka) as Pl.
 assert (U7:4^7<=lin3e83_law.uK ka) by (unfold lin3e83_law.uK;apply Z.pow_le_mono_r;lia). change (4^7) with 16384 in U7.
 assert (PB:125000<=pK ka) by lia.
 assert (EP:2^38*pK ka^8<=2^s).
 { pose proof (exp_poly (pK ka) ltac:(lia)) as G. assert (2^(2*pK ka/5)<=2^s) by (apply Z.pow_le_mono_r;lia). lia. }
 assert (MP:rungMarg ka<=2^31*pK ka^8) by (apply marg_poly;lia).
 assert (Pp:0<=pK ka^8) by (apply Z.pow_nonneg;lia).
 assert (Pq:pK ka<=pK ka^8).
 { clear -PB. replace (pK ka^8) with (pK ka*pK ka^7) by ring. assert (0<pK ka^7) by (apply Z.pow_pos_nonneg;lia). nia. }
 assert (T0:0<2^s) by (apply Z.pow_pos_nonneg;lia).
 assert (O1:1<=o).
 { destruct (Z_lt_le_dec o 1) as [Q|Q];[|exact Q]. exfalso. assert (o<=0) by lia.
   assert (o=0 \/ o<0) as [->|Q2] by lia;[discriminate|]. assert (2^s*o<0) by (clear -T0 Q2;nia). lia. }
 assert (Sp:s+30<pK ka).
 { assert (A1:2^s*2^30<=5*(N4*m)) by (rewrite Hm;clear -T0 O1;nia). rewrite <-Z.pow_add_r in A1 by lia.
   apply (Z.pow_lt_mono_r_iff 2);[lia|unfold lin3e83_law.pK;lia|]. fold a. lia. }
 set (al:=2^(pK ka-s-3)).
 assert (Ha:a=8*2^s*al).
 { unfold a,al. change 8 with (2^3). rewrite <-!Z.pow_add_r by lia. f_equal. ring. }
 assert (Al:1<=al) by (unfold al;assert (2^0<=2^(pK ka-s-3)) by (apply Z.pow_le_mono_r;lia);lia).
 assert (T8:8<=2^s) by (assert (2^3<=2^s) by (apply Z.pow_le_mono_r;lia);lia).
 destruct (Z.odd_spec o) as [Ho _]. destruct (Ho Od) as (j & Hoj). clear Ho.
 assert (T10:1024<=2^s) by (assert (2^10<=2^s) by (apply Z.pow_le_mono_r;lia);lia).
 assert (Ab:1024<=a) by (rewrite Ha;clear -T10 Al;nia).
 assert (SA:2^s<=a) by (rewrite Ha;clear -T8 Al;nia).
 unfold exactOK. cbv zeta. fold X. split;[lia|].
 destruct (Z_lt_le_dec (15*c) (lin3ya5_price.sideTop b*X)) as [Sd|Sd];[left;exact Sd|]. right.
 destruct (Z_lt_le_dec (472*X) (15*c)) as [Sd2|Sd2];[left;exact Sd2|]. right.
 set (P:=Z.of_nat (PK ka)) in *.
 set (E:=lin3e775_walk.shortE (PK ka) (PK ka) (24*X-c)).
 pose proof (lin3xv3_price.even_form (PK ka) (PK ka) (24*X-c) ltac:(unfold PK;lia)) as Ef. fold E in Ef. fold X in Ef.
 replace (X*(24*X-c)) with (24*(X*X)-X*c) in Ef by ring.
 set (r:=Z.of_nat w-16-6*P-E).
 assert (Hr:15*r=15*Z.of_nat w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76)) by (unfold r;lia).
 destruct (need_form ka b ltac:(lia)) as (de & Nn & HL & Db). cbv zeta in Nn,HL. change (4^Z.of_nat (PK ka)) with X in HL. fold P in Db.
 set (Lt:=Z.of_N (LpN (lin3xw2_room.topB b (2*PK ka+2)))) in *.
 set (nd:=Z.of_N (lin3xw2_room.needB b (2*PK ka+2))) in *.
 set (U:=lin3xw2_room.unitB b) in *.
 assert (Hu:U=1 \/ U=4) by (unfold U,lin3xw2_room.unitB;destruct b;auto).
 assert (Hn:3*nd=128*U*(X*X)-8+3*de) by (clear -Nn HL;lia).
 set (S:=6400*lin3e83_law.uK ka+360*P+1660+60*de).
 assert (SB:Z.abs S<=2^15*pK ka) by (unfold S;clear -Db U1 Pl Pe PB;lia).
 assert (Big:180*(rungMarg ka+3)+3*Z.abs S+480<=4*2^s) by (clear -SB EP MP Pq Pp PB;lia).
 assert (Sa:Z.abs S<=a).
 { clear -SA SB EP Pq PB Pp. lia. }
 pose proof (far_zero a X P (lin3e83_law.uK ka) m (2^s) o j al U de (Z.of_nat w) c r HX Hw Hc Hr Hm Hoj Ha T8 Al Hsz M0 nd Ab Hn ltac:(lia) Sa) as FZ.
 pose proof (far_cut a X P (lin3e83_law.uK ka) m (2^s) o j al U de (Z.of_nat w) c r HX Hw Hc Hr Hm Hoj Ha (Z.lt_le_incl _ _ T0)) as FC.
 unfold dN in FZ,FC.
 assert (XX:1048576*(a*a)<=X*1).
 { rewrite HX. clear -Ab. assert (a*a*1048576<=a*a*(a*a)) by (apply Z.mul_le_mono_nonneg_l;nia). nia. }
 assert (MA:rungMarg ka<=a*a) by (rewrite <-P0;apply marg_p4;lia).
 assert (M100:=marg_100 ka).
 assert (PA:P+100<=a) by (clear -Pe SA Pq Pp PB EP;lia).
 clear Hw Hc Ef Hm Hsz Sv EP MP Pq Pp U1 Pl.
 assert (AA:a<=a*a) by (clear -Ab;nia).
 destruct (Z_lt_le_dec (nd-r) 0) as [Dn|Dp].
 - left. unfold billN. cbv zeta. fold X P. fold U. rewrite P0. clear -Hr HL Nn FZ Dn Db XX PA AA. lia.
 - right. exists r. split;[unfold rungN15;cbv zeta;fold X P;exact Hr|].
   assert (XXc:X*(15*c)<=X*(472*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (XXb:X*1<=X*X) by (apply Z.mul_le_mono_nonneg_l;lia).
   replace (X*(15*c)) with (15*(X*c)) in XXc by ring. replace (X*(472*X)) with (472*(X*X)) in XXc by ring.
   assert (R17:256*(X*X)-90*P-164<=15*r) by (clear -Hr XXc Wl;lia).
   split;[clear -R17 XXb XX PA AA;lia|].
   assert (Edge:forall w',(P0K ka+2<=w')%nat -> forall cc,cc=2 \/ cc=5 -> rungMarg ka+3<=Z.abs (nd-r-cc*Z.of_N (LpN w'))).
   { intros w' W' cc Hcc. destruct (cut_form w' s S0 ltac:(unfold lin3e83_law.pK in Sp;lia)) as (be & Hbe).
     pose proof (FC nd (Z.of_N (LpN w')) be cc Hn Hbe) as F. fold S in F. destruct Hcc as [-> | ->];lia. }
   assert (L0:3*Z.of_N (LpN (P0K ka+2))=64*(a*a)-1).
   { pose proof (lin3e17_law.LpN_Z (P0K ka+2)) as Lz. rewrite Lz. replace (Z.of_nat (Datatypes.S (P0K ka+2)%nat)) with (3+pK ka) by (unfold lin3e83_law.pK;lia).
     assert (F:4^pK ka=a*a) by (rewrite <-P0,lin3e93_sweep.p4_eq;reflexivity).
     rewrite Z.pow_add_r by (unfold lin3e83_law.pK;lia). change (4^3) with 64. rewrite F. reflexivity. }
   assert (Tw:(P0K ka+2<=lin3xw2_room.topB b (2*PK ka+2))%nat) by (unfold lin3xw2_room.topB,PK;destruct b;lia).
   destruct (lin3xs8_ladder.pick (rungMarg ka) (nd-r) (P0K ka+2) ltac:(lia) ltac:(lia) (fun w' H=>Edge w' H 2 (or_introl eq_refl)) (lin3xw2_room.topB b (2*PK ka+2)-(P0K ka+2)))
     as (w' & W1 & W2).
   { replace (P0K ka+2+(lin3xw2_room.topB b (2*PK ka+2)-(P0K ka+2)))%nat with (lin3xw2_room.topB b (2*PK ka+2)) by lia. fold Lt. lia. }
   exists w'. split;[lia|]. cbv zeta. fold nd. split;[exact W2|].
   pose proof (Edge w' (proj1 W1) 5 (or_intror eq_refl)). lia.
Qed.
