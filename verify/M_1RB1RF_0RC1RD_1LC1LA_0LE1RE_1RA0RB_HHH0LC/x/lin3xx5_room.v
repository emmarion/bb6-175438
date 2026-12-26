From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d18_late lin3e111_conv lin3k_phi lin3e0_fastphi lin3e98_frz0 lin3e136_gap lin3w58_band lin3v08_word lin3w58_life lin3e105_skel.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e111_marg lin3xs6_z_e714_reserve lin3e714_train lin3e17_law lin3e216_room lin3e213_train lin3e222_pair lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e77_real lin3e126_foldz lin3f15_child lin3v07_zero lin3xs8_ladder.
From L3 Require Import lin3e221_loop lin3e20_zone lin3m2_ahalf lin3b1_jump lin3e0_fastphi lin3e213_pair lin3e222_pair lin3e223_place lin3e35_kap lin3e93_sweep.
From L3 Require Import lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e213_train lin3e216_room lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
From L3 Require lin3xt6_core lin3xs8_ladfold lin3xw2_fold lin3xw2_marg lin3xw2_kfold lin3xw2_kmarg lin3xw2_room lin3e123_tg.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation BQ := lin3e111_marg.BQ.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Local Notation StepB := lin3xt6_core.StepB.
Local Opaque BQ p4.
(* lin3xx5_room: THE SHORT WORD WITH TOO LITTLE ROOM, the margin sharpened from 4^P0K to a polynomial.  X = 4^PK, p = 2 PK + 2.
   rungMarg   : 2048 (ceiling + 2)^4, ceiling = (4 P0K + 16)^2: every pair count the reading meets has BQ <= rungMarg (marg_BQ), and rungMarg <= 4^P0K (marg_p4).
   rungOKm    : lin3xw2_room.rungOK with the margin rungMarg: d = need - rest on a rung w, 2 L_w + M < d <= 8 L_w - M, |d - 5 L_w| >= M + 3.
   rung_readm : lin3xw2_room.rung_read under rungOKm: the same exit (KV, digit x, residue of the older word's gap).  The proof is lin3xw2's with the margin replaced.
   Level a variable; no route.  Mentions rOK and margin.  Not a statement that the machine never halts. *)
Definition rungMarg ka : Z := (2048*(Z.of_nat (lin3e707_train.ceiling ka)+2)^4)%Z.
Lemma marg_BQ ka y : y<=lin3e707_train.ceiling ka -> (BQ y<=rungMarg ka)%Z.
Proof.
 intro Y. pose proof (lin3e123_tg.BQ_poly y) as B. unfold rungMarg.
 assert ((Z.of_nat y+2)^4<=(Z.of_nat (lin3e707_train.ceiling ka)+2)^4)%Z by (apply Z.pow_le_mono_l;lia). lia.
Qed.
Lemma marg_100 ka : (100<=rungMarg ka)%Z.
Proof. unfold rungMarg. assert (16<=(Z.of_nat (lin3e707_train.ceiling ka)+2)^4)%Z by (change 16%Z with (2^4)%Z;apply Z.pow_le_mono_l;lia). lia. Qed.
Lemma marg_p4 ka : 3<=ka -> (rungMarg ka<=p4 (P0K ka))%Z.
Proof.
 intro K. destruct (lin3e707_token.large_scale ka K) as (Big & _). unfold rungMarg,lin3e707_train.ceiling. set (p:=P0K ka) in *. clearbody p.
 pose proof (Nat.div_mod p 2 ltac:(lia)). pose proof (Nat.mod_upper_bound p 2 ltac:(lia)). set (x:=(p/2)%nat).
 pose proof (lin3e123_tg.pow4_grow x ltac:(unfold x;lia)) as A.
 change (2^43)%Z with 8796093022208%Z in A.
 pose proof (lin3e707_cost.half_square p) as D. fold x in D.
 set (q:=((4*p+16)^2)%nat).
 assert (L:(Z.of_nat q+2<=100*(Z.of_nat x+2)^2)%Z).
 { assert (T:(4*p+16+1<=10*(x+2))%nat) by (unfold x;lia). unfold q. rewrite Nat.pow_2_r. rewrite Nat2Z.inj_mul.
   assert (S1:((Z.of_nat (4*p+16)+1)^2<=(10*(Z.of_nat x+2))^2)%Z) by (apply Z.pow_le_mono_l;lia).
   clear A D. set (z:=Z.of_nat (4*p+16)) in *. nia. }
 assert (B:((Z.of_nat q+2)^4<=(100*(Z.of_nat x+2)^2)^4)%Z) by (apply Z.pow_le_mono_l;lia).
 assert (C:(0<=(Z.of_nat x+2)^4)%Z) by (apply Z.pow_nonneg;lia).
 assert (Sq:((8796093022208*(Z.of_nat x+2)^4)*(8796093022208*(Z.of_nat x+2)^4)<=2*p4 x*(2*p4 x))%Z) by (apply Z.mul_le_mono_nonneg;lia).
 replace ((100*(Z.of_nat x+2)^2)^4)%Z with (100000000*((Z.of_nat x+2)^4*(Z.of_nat x+2)^4))%Z in B by ring.
 replace (2*p4 x*(2*p4 x))%Z with (4*(p4 x*p4 x))%Z in Sq by ring.
 rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
(* the rung condition with the margin rungMarg in place of 4^P0K: everything after the mod-4 condition *)
Definition rungNm ka (b:bool) (rest:Z) : Prop := exists w,P0K ka+2<=w<=lin3xw2_room.topB b (2*PK ka+2) /\ let d:=(Z.of_N (lin3xw2_room.needB b (2*PK ka+2))-rest)%Z in
 (2*Z.of_N (LpN w)+rungMarg ka<d<=8*Z.of_N (LpN w)-rungMarg ka)%Z /\ (rungMarg ka+3<=Z.abs (d-5*Z.of_N (LpN w)))%Z.
Definition rungOKm ka b (rest:nat) : Prop := rest mod 4=3 /\ rungNm ka b (Z.of_nat rest).
Local Notation short_d := lin3xw2_room.short_d.
Local Notation topB := lin3xw2_room.topB.
Local Notation needB := lin3xw2_room.needB.
Local Notation testB := lin3xw2_room.testB.
Lemma rung_testm ka b w rest : 3<=ka -> rest mod 4=3 -> P0K ka+2<=w<=topB b (2*PK ka+2) -> let d:=short_d ka b rest in
 (2*Z.of_N (LpN w)+rungMarg ka<d<=8*Z.of_N (LpN w)-rungMarg ka)%Z -> (rungMarg ka+3<=Z.abs (d-5*Z.of_N (LpN w)))%Z ->
 testB b (2*PK ka+2) w (N.of_nat rest)=true /\ (Z.of_N (N.of_nat rest+8*LpN w-needB b (2*PK ka+2))=8*Z.of_N (LpN w)-d)%Z.
Proof.
 intros K M4 W d Hd H5. destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 destruct (lin3v08_word.short_word_cost ka K) as (_ & _ & N1 & _ & N2).
 assert (Nm:(Z.of_N (needB b (2*PK ka+2)) mod 4=0)%Z) by (destruct b;[exact N1|exact N2]). clear N1 N2.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (W0:2<=w /\ w<=2*PK ka+2 /\ (b=true -> S w<=2*PK ka+2)) by (unfold topB in W;destruct b;repeat split;try (intros;discriminate);lia).
 assert (Bw:(BQ w<=rungMarg ka)%Z) by (apply marg_BQ;unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;nia). pose proof (marg_p4 ka K) as MP4. pose proof (marg_100 ka) as M100.
 pose proof (lin3xs8_ladder.poly_BQ w) as Po.
 set (nd:=needB b (2*PK ka+2)) in *.
 assert (E:(Z.of_N (N.of_nat rest+8*LpN w-nd)=8*Z.of_N (LpN w)-d)%Z /\ (nd<=N.of_nat rest+8*LpN w)%N) by (unfold d,short_d in *;fold nd in Hd,H5|-*;split;lia).
 destruct E as (E & Nd). split;[|exact E].
 assert (R3:((N.of_nat rest+8*LpN w-nd) mod 4=3)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,E. unfold d,short_d. fold nd. pose proof (Nat.div_mod_eq rest 4) as D. rewrite M4 in D.
   pose proof (Z.div_mod (Z.of_N nd) 4 ltac:(discriminate)) as D2. rewrite Nm in D2.
   replace (8*Z.of_N (LpN w)-(Z.of_N nd-Z.of_nat rest))%Z with (3+(2*Z.of_N (LpN w)-Z.of_N nd/4+Z.of_nat (rest/4))*4)%Z by lia.
   rewrite Z.mod_add by discriminate. reflexivity. }
 assert (Core:(N.leb (N.of_nat (lin3w58_life.polyL w)+12*N.of_nat w) (2*(N.of_nat rest+8*LpN w-nd)) &&
   (N.leb (N.of_nat rest+8*LpN w-nd+12) (3*LpN w) || (N.leb (3*LpN w+5*N.of_nat w) (N.of_nat rest+8*LpN w-nd) && N.leb (N.of_nat rest+8*LpN w-nd+11) (6*LpN w))))%bool=true).
 { generalize dependent (N.of_nat rest+8*LpN w-nd)%N. intros e E R3. generalize dependent (lin3w58_life.polyL w). intros pol Po.
   clearbody d. clear - Hd H5 Bw Po E.
   replace (N.leb (N.of_nat pol+12*N.of_nat w) (2*e)) with true by (symmetry;apply N.leb_le;lia).
   cbn [andb]. apply orb_true_iff. destruct (Z_lt_le_dec d (5*Z.of_N (LpN w))) as [C|C].
   - right. apply andb_true_iff. split;apply N.leb_le;lia.
   - left. apply N.leb_le. lia. }
 apply andb_true_iff in Core as [Co1 Co2]. apply N.leb_le in Nd. destruct W0 as (W0 & W1 & W2).
 assert (L0:(2<=?w)=true) by (apply Nat.leb_le;exact W0). assert (L1:(w<=?2*PK ka+2)=true) by (apply Nat.leb_le;exact W1).
 unfold testB,nd,needB in *. destruct b.
 - assert (L2:(S w<=?2*PK ka+2)=true) by (apply Nat.leb_le;exact (W2 eq_refl)).
   unfold lin3xw2_kfold.kB,lin3xs8_ladfold.ladE. cbv zeta. rewrite R3,L0,L2,Nd,Co1,Co2. reflexivity.
 - unfold lin3xw2_fold.keB,lin3xw2_fold.keE. cbv zeta. rewrite R3,L0,L1,Nd,Co1,Co2. reflexivity.
Qed.
Theorem rung_readm r ka b x q s rest G0 : let p:=2*PK ka+2 in let Y:=p4 (upperP ka) in
 x<=1 -> rOK r -> 3<=ka -> rungOKm ka b rest -> lin3f15_child.rearPrice ka G0 -> 64<=q -> q+2*p+8<=lin3e707_train.ceiling ka ->
 (if b then margin r Y K1 (1-x) q 0 s else margin r Y KE x q 0 s) ->
 exists obj len a,StepB s obj len a /\ margin r Y KV x (q+2*p+6+(if b then 1-x else 1)) (rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))) a /\
  forall Z,obj Z=WOv (2*PK ka+3) *> [S0]^^rest *> lin3e222_pair.olderGap ka G0 Z.
Proof.
 intros p Y X1 R0 K (M4 & w & W & Hd & H5) (Bc & Wlo & Whi) Q64 Qc M. cbv zeta in Hd,H5. fold (short_d ka b rest) in Hd,H5.
 destruct (rung_testm ka b w rest K M4 W Hd H5) as (TB & Ee). fold p in TB,Ee,W.
 destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256) by (unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;lia).
 assert (Wp:w<=p) by (unfold topB in W;destruct b;lia).
 set (P:=upperP ka) in *. set (g1:=N.of_nat rest) in *. set (g2:=N.of_nat G0) in *.
 assert (Ep:2*PK ka+3=p+1) by (unfold p;lia). rewrite Ep in Bc,Wlo,Whi|-*.
 pose proof (lin3xs8_ladder.bnE_bneed _ _ Bc) as EB.
 assert (Hg2:(lin3v07_zero.bnE (p+1)<=g2)%N).
 { rewrite EB. unfold lin3e51_wakef.bchk in Bc. apply andb_true_iff in Bc as [_ Bc]. apply N.leb_le in Bc. exact Bc. }
 assert (Ce:(4*P0K ka+16)^2=lin3e707_train.ceiling ka) by (rewrite Cl,Nat.pow_2_r;lia).
 assert (SC:forall y,y<=q+2*p+8 -> (BQ y<=rungMarg ka)%Z).
 { intros y Hy. apply marg_BQ. lia. }
 pose proof (marg_p4 ka K) as MP4. pose proof (marg_100 ka) as M100.
 assert (C1:(p4 (P0K ka)<=p4 P)%Z) by (apply lin3e216_room.compare_p4;unfold P in *;lia).
 assert (L6:forall y,P0K ka+1<=y -> (4*p4 (P0K ka)<=Z.of_N (3*LpN y)+1)%Z).
 { intros y Hy. pose proof (lin3e17_law.LpN_Z y) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (lin3e216_room.compare_p4 _ _ Hy) as Cy. replace (P0K ka+1) with (S (P0K ka)) in Cy by lia. rewrite lin3e213_train.fourS in Cy. lia. }
 pose proof (lin3e111_conv.p4_pos (P0K ka)) as PP.
 assert (PB:(100<=p4 (P0K ka))%Z).
 { pose proof (lin3e216_room.compare_p4 4 (P0K ka) ltac:(lia)) as C4. rewrite (p4_eq 4) in C4. change (4^Z.of_nat 4)%Z with 256%Z in C4. lia. }
 pose proof (L6 w ltac:(lia)) as L6a. pose proof (L6 (p-1) ltac:(unfold p;lia)) as L6b. pose proof (L6 p ltac:(unfold p;lia)) as L6c.
 assert (L4:(Z.of_N (LpN (p+1))=4*Z.of_N (LpN p)+1)%Z) by (replace (p+1) with (S p) by lia;apply lin3xs8_ladder.LpN_S).
 assert (Lww:(Z.of_N (LpN w)<=Z.of_N (LpN p))%Z).
 { destruct (lin3xs8_ladfold.deep_L w (p-w)) as (l3 & Lw1 & _). replace (w+(p-w)) with p in Lw1 by lia. rewrite !LpN_eq. lia. }
 assert (Lim:q+2*p+8<=lin3e714_train.limit P).
 { unfold lin3e714_train.limit. rewrite UPe,Nat.pow_2_r. unfold p in *. rewrite PKe in *. nia. }
 assert (Gb:(p4 P<=Z.of_N (g2-lin3v07_zero.bnE (p+1))<=64*p4 P)%Z) by (rewrite EB;split;[exact Wlo|exact Whi]).
 set (e:=(g1+8*LpN w-needB b p)%N) in *. set (d:=short_d ka b rest) in *.
 assert (Eb1:(rungMarg ka<=Z.of_N e<=6*Z.of_N (LpN w)-rungMarg ka)%Z) by lia.
 assert (Tape:forall Z,lin3xs8_ladfold.ladO p g1 g2 Z=WOv (p+1) *> [S0]^^rest *> lin3e222_pair.olderGap ka G0 Z).
 { intro Z0. unfold lin3xs8_ladfold.ladO,lin3e222_pair.olderGap,g1,g2. rewrite !Nat2N.id.
   replace (sizeM ka) with (S (p+1)) by (unfold sizeM,PEof,p;lia).
   rewrite lin3e77_real.WOv_fzB by lia. replace (p+1) with (S p) by lia. rewrite lin3e77_real.WOv_fzB by (unfold p;lia). reflexivity. }
 rewrite <-EB. fold g2. exists (lin3xs8_ladfold.ladO p g1 g2),(lin3xs8_ladfold.ladL p g1 g2).
 unfold testB,needB in *. unfold Y in *. destruct b.
 - destruct (lin3xw2_kmarg.k_word r P p w (1-x) q 0 s g1 g2 ltac:(lia) R0 ltac:(unfold P in *;lia) ltac:(unfold P,p in *;lia) Q64 Lim TB Hg2) as (a & V & Ma).
   + pose proof (SC q ltac:(lia)). unfold lin3xw2_kfold.kN,lin3xs8_ladfold.ladX,lin3xs8_ladfold.ladE. fold e. destruct (Nat.eqb (S w) p);lia.
   + pose proof (SC (q+(p-w)) ltac:(lia)). lia.
   + pose proof (SC (q+(1-x)+p) ltac:(lia)). unfold lin3xs8_ladfold.ladR,lin3xs8_ladfold.ladE. fold e. lia.
   + pose proof (SC (q+(1-x)+2*p+3) ltac:(lia)). lia.
   + left. reflexivity.
   + exact M.
   + exists a. split;[exact (lin3xw2_kfold.k_motion _ _ _ _ _ _ V)|]. split;[|exact Tape].
     replace (1-(1-x)) with x in Ma by lia. replace (q+2*p+6+(1-x)) with (q+(1-x)+2*p+6) by lia. exact Ma.
 - destruct (lin3xw2_marg.ke_word r P p w x q s g1 g2 X1 R0 ltac:(unfold P in *;lia) ltac:(unfold P,p in *;lia) Q64 Lim TB Hg2) as (a & V & Ma).
   + pose proof (SC q ltac:(lia)). unfold lin3xw2_fold.keZ,lin3xw2_fold.keX,lin3xw2_fold.keE. fold e. destruct (Nat.eqb w p);lia.
   + pose proof (SC (q+x+(p-w)) ltac:(lia)). lia.
   + pose proof (SC (q+1+p) ltac:(lia)). unfold lin3xw2_fold.keR,lin3xw2_fold.keE. fold e. lia.
   + pose proof (SC (q+2*p+4) ltac:(lia)). lia.
   + exact M.
   + exists a. split;[exact (lin3xw2_fold.ke_motion _ _ _ _ _ _ V)|]. split;[|exact Tape].
     replace (q+2*p+6+1) with (q+2*p+7) by lia. exact Ma.
Qed.
(* the need in units of X^2 = 16^PK, and the cuts 2-adically *)
Lemma need_form ka b : 3<=ka -> let X:=(4^Z.of_nat (PK ka))%Z in let top:=topB b (2*PK ka+2) in
 exists de,(Z.of_N (needB b (2*PK ka+2))=8*Z.of_N (LpN top)+de /\ 3*Z.of_N (LpN top)+1=16*lin3xw2_room.unitB b*(X*X) /\ -(10*Z.of_nat (PK ka)+22)<=de<=1)%Z.
Proof.
 intros K X top. destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (Nd:(8*Z.of_N (LpN top)-5*Z.of_nat (2*PK ka+2)-12<=Z.of_N (needB b (2*PK ka+2))<=8*Z.of_N (LpN top)+1)%Z).
 { destruct (lin3w58_band.fzcl_m4 (2*PK ka+2) ltac:(lia)) as (z & Ez & Bz). unfold needB,top,topB. destruct b.
   - unfold lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq,Ez. rewrite !LpN_eq. pose proof (lin3d18_late.Lp_ge (2*PK ka+2-1)). lia.
   - pose proof (lin3e98_frz0.frz_room0 (2*PK ka+2)) as R0. rewrite <-lin3e51_wakef.fzcl_eq,Ez in R0. unfold lin3v07_zero.bnE. rewrite LpN_eq. pose proof (lin3d18_late.Lp_ge (2*PK ka+2)). lia. }
 exists (Z.of_N (needB b (2*PK ka+2))-8*Z.of_N (LpN top))%Z. split;[lia|]. split;[|lia].
 pose proof (lin3e17_law.LpN_Z top) as Lz. unfold top,topB,lin3xw2_room.unitB,X in *. destruct b.
 - replace (Z.of_nat (S (2*PK ka+2-1))) with (2+Z.of_nat (PK ka)+Z.of_nat (PK ka))%Z in Lz by lia. rewrite !Z.pow_add_r in Lz by lia. change (4^2)%Z with 16%Z in Lz. lia.
 - replace (Z.of_nat (S (2*PK ka+2))) with (3+Z.of_nat (PK ka)+Z.of_nat (PK ka))%Z in Lz by lia. rewrite !Z.pow_add_r in Lz by lia. change (4^3)%Z with 64%Z in Lz. lia.
Qed.
Lemma cut_form w s : (0<=s)%Z -> (s+3<=2*Z.of_nat w+2)%Z -> exists be,(3*Z.of_N (LpN w)=8*2^s*be-1)%Z.
Proof.
 intros S0 Sw. pose proof (lin3e17_law.LpN_Z w) as Lz. exists (2^(2*Z.of_nat w+2-s-3))%Z.
 replace (4^Z.of_nat (S w))%Z with (2^(2*Z.of_nat w+2))%Z in Lz.
 - replace (8*2^s*2^(2*Z.of_nat w+2-s-3))%Z with (2^(3+s+(2*Z.of_nat w+2-s-3)))%Z by (rewrite !Z.pow_add_r by lia;reflexivity).
   replace (3+s+(2*Z.of_nat w+2-s-3))%Z with (2*Z.of_nat w+2)%Z by ring. lia.
 - change 4%Z with (2^2)%Z. rewrite <-Z.pow_mul_r by lia. f_equal. lia.
Qed.
