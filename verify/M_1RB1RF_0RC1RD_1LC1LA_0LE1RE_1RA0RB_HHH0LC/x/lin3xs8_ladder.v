From L3 Require lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e111_marg lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e222_pair lin3e223_place lin3e35_kap lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e714_train lin3e77_real lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3f15_child lin3v07_zero lin3w58_marg lin3w58_tight lin3w59_word lin3w58_band lin3w58_rest lin3w58_life lin3xs8_ladfold lin3xs8_ladmarg lin3xg0_room lin3v08_word lin3v07_marg lin3v04_frozen lin3e126_foldz lin3e731_render lin3e136_foldv lin3i03_meter lin3e707_train lin3e136_gap lin3e699_pin lin3f01_enter lin3f01_trail lin3w59_bridge.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e213_pair lin3e222_pair lin3e223_place lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e707_train lin3f10_guard lin3e213_train lin3e216_room lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation BQ := lin3e111_marg.BQ.
Lemma bnE_bneed p g : lin3e51_wakef.bchk p g=true -> lin3v07_zero.bnE p=lin3e51_wakef.bneed p.
Proof.
 intro B. unfold lin3e51_wakef.bchk in B. apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [_ F].
 apply Nat.eqb_eq in F. rewrite lin3e51_wakef.fzcl_eq in F.
 pose proof (lin3e98_frz0.frz_room0 p) as R.
 unfold lin3v07_zero.bnE,lin3e51_wakef.bneed. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
(* lin3xs8_ladder (gen_lad.py from lin3w59_bridge.v and lin3xg0_room.v): shortCollide for the short word with ANY room from 33 X^2 to 200 X^2, X = 4^PK, except thin strips.  Level a variable; every route (no route is named).
   collide_from_ladder: small register at level w; collide_from_room_sharp: the room law down to the need itself (128/3 X^2) plus 4^P0K.  Not a statement that the machine never halts. *)
Theorem collide_from_ladder ka w rest G0 :
 3<=ka -> P0K ka<=w -> lin3xs8_ladfold.ladB (2*PK ka+2) w (N.of_nat rest)=true -> lin3f15_child.rearPrice ka G0 ->
 lin3w59_word.shortCollide ka rest G0.
Proof.
 intros K W0 TB (Bc & Wlo & Whi) qe c s0 Ec Q66 Qc M.
 destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 set (p:=2*PK ka+2) in *. set (P:=upperP ka) in *.
 set (g1:=N.of_nat rest) in *. set (g2:=N.of_nat G0) in *.
 assert (Ep:2*PK ka+3=p+1) by (unfold p;lia).
 rewrite Ep in Bc,Wlo,Whi|-*.
 pose proof (bnE_bneed _ _ Bc) as EB.
 assert (Hg2:(lin3v07_zero.bnE (p+1)<=g2)%N).
 { rewrite EB. unfold lin3e51_wakef.bchk in Bc. apply andb_true_iff in Bc as [_ Bc]. apply N.leb_le in Bc. exact Bc. }
 assert (Ce:(4*P0K ka+16)^2=lin3e707_train.ceiling ka) by (rewrite Cl,Nat.pow_2_r;lia).
 assert (SC:forall x,x<=lin3e707_train.ceiling ka -> (BQ x<=p4 (P0K ka))%Z).
 { intros x Hx. apply lin3e707_cost.small_cost;[lia|rewrite Ce;exact Hx]. }
 assert (C1:(p4 (P0K ka)<=p4 P)%Z) by (apply lin3e216_room.compare_p4;unfold P in *;lia).
 assert (L6:forall y,P0K ka<=y -> (p4 (P0K ka)<=Z.of_N (6*LpN y))%Z).
 { intros y Hy. pose proof (lin3e17_law.LpN_Z y) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (lin3e216_room.compare_p4 _ _ Hy). lia. }
 destruct (lin3xs8_ladfold.ladB_ok p w g1 TB) as ((Hw & Hp) & (Ba & Bb & Bm) & _).
 destruct (lin3xs8_ladfold.ladY_eq p w g1 TB) as (TY & _).
 assert (ER:(Z.of_N (lin3xs8_ladfold.ladR p w g1)=
   Z.of_N (6*LpN (p+1))-Z.of_N (8*LpN w)-2*Z.of_N (lin3xs8_ladfold.ladE p w g1)-20)%Z).
 { unfold lin3xs8_ladfold.ladR. lia. }
 assert (E6:(2*Z.of_N (lin3xs8_ladfold.ladE p w g1)<=12*Z.of_N (LpN w))%Z).
 { rewrite LpN_eq. destruct Bb as [Bb|(_ & Bb)];lia. }
 assert (L64:(Z.of_N (LpN (p+1))=64*Z.of_N (LpN (p-2))+21)%Z).
 { pose proof (lin3e17_law.LpN_Z (p+1)) as A1. pose proof (lin3e17_law.LpN_Z (p-2)) as A2.
   replace (Z.of_nat (S (p+1))) with (Z.of_nat (S (p-2))+3)%Z in A1 by lia.
   rewrite Z.pow_add_r in A1 by lia. change (4^3)%Z with 64%Z in A1. lia. }
 pose proof (L6 w W0) as L6a.
 assert (Lww:(Z.of_N (LpN w)<=Z.of_N (LpN (p-2)))%Z) by (destruct (lin3xs8_ladfold.deep_L w (p-2-w)) as (l3 & Lw1 & Lw2);replace (w+(p-2-w)) with (p-2) in Lw1 by lia;rewrite !LpN_eq;lia).
 pose proof (L6 (p-2) ltac:(unfold p;lia)) as L6c.
 assert (TR:(BQ (S (S qe)+(p-2))<=Z.of_N (lin3xs8_ladfold.ladR p w g1))%Z).
 { pose proof (SC (S (S qe)+(p-2)) ltac:(unfold p in *;lia)) as S1. rewrite ER. lia. }
 assert (EBz:Z.of_N (g2-lin3v07_zero.bnE (p+1))=Z.of_N (N.of_nat G0-lin3e51_wakef.bneed (p+1))) by (rewrite EB;reflexivity).
 pose proof (SC (S (S qe)+(p-2)+2+(p+1)) ltac:(unfold p in *;lia)) as S2.
 pose proof (SC qe ltac:(lia)) as S3. pose proof (SC (qe+(p-2-w)+2) ltac:(unfold p in *;lia)) as S4.
 pose proof (L6 (p-1) ltac:(unfold p;lia)) as L6b.
 assert (Lim:qe+2*p+6<=lin3e714_train.limit P).
 { unfold lin3e714_train.limit. rewrite UPe,Nat.pow_2_r. unfold p in *. rewrite PKe in *. nia. }
 destruct (lin3xs8_ladmarg.lad_word 9 P p w 0 qe c s0 g1 g2 ltac:(unfold rOK;lia) ltac:(unfold P in *;lia) ltac:(unfold P,p in *;lia)
   Q66 Lim TB Hg2 ltac:(lia) TR ltac:(cbn [Nat.eqb];rewrite EBz;lia) ltac:(lia) ltac:(lia) M) as (a & V & Ma).
 cbn [Nat.eqb lin3e105_skel.flipH] in Ma.
 exists (lin3xs8_ladfold.ladO p g1 g2),(lin3xs8_ladfold.ladL p g1 g2),a.
 split;[exact (lin3xs8_ladfold.lad_motion _ _ _ _ _ _ V)|]. split.
 - replace (qe+4*PK ka+10) with (S (S qe)+2*p+4) by (unfold p;lia).
   rewrite <-EB. exact Ma.
 - intro X. unfold lin3xs8_ladfold.ladO,lin3e222_pair.olderGap,g1,g2. rewrite !Nat2N.id.
   replace (sizeM ka) with (S (p+1)) by (unfold sizeM,PEof,p;lia).
   rewrite lin3e77_real.WOv_fzB by lia. replace (p+1) with (S p) by lia.
   rewrite lin3e77_real.WOv_fzB by (unfold p;lia). reflexivity.
Qed.
Theorem collide_from_room_sharp ka rest G0 :
 let XX:=(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))%Z in
 3<=ka -> rest mod 4=3 -> (Z.of_N (lin3e126_foldz.bneedG (2*PK ka+2))+p4 (P0K ka)+3<=Z.of_nat rest<=200*XX)%Z -> lin3f15_child.rearPrice ka G0 ->
 lin3w59_word.shortCollide ka rest G0.
Proof.
 intros XX K M4 (R1 & R2) (Bc & Wlo & Whi) qe c s0 Ec Q66 Qc M.
 destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 destruct (lin3v08_word.short_word_cost ka K) as (W1 & W2 & W3 & _). cbv zeta in W2. fold XX in W2.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Ce:(4*P0K ka+16)^2=lin3e707_train.ceiling ka) by (rewrite Cl,Nat.pow_2_r;lia).
 assert (EX:XX=p4 (2*PK ka)) by (unfold XX;rewrite p4_eq,<-Z.pow_add_r by lia;f_equal;lia).
 set (p:=2*PK ka+2) in *. set (P:=upperP ka) in *.
 set (g1:=N.of_nat rest) in *. set (g2:=N.of_nat G0) in *.
 assert (Eg:Z.of_N g1=Z.of_nat rest) by (unfold g1;lia).
 assert (SC:forall x,x<=lin3e707_train.ceiling ka -> (BQ x<=p4 (P0K ka))%Z).
 { intros x Hx. apply lin3e707_cost.small_cost;[lia|rewrite Ce;exact Hx]. }
 assert (C0:(p4 (P0K ka)<=XX)%Z) by (rewrite EX;apply lin3e216_room.compare_p4;lia).
 assert (C1:(16*XX<=p4 P)%Z).
 { rewrite EX. replace (16*p4 (2*PK ka))%Z with (p4 (2*PK ka+2)) by (rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia;change (4^Z.of_nat 2)%Z with 16%Z;ring).
   apply lin3e216_room.compare_p4. unfold P in *. lia. }
 assert (L6:forall y,P0K ka<=y -> (p4 (P0K ka)<=Z.of_N (6*LpN y))%Z).
 { intros y Hy. pose proof (lin3e17_law.LpN_Z y) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (lin3e216_room.compare_p4 _ _ Hy). lia. }
 assert (U6:forall y,S y<=P -> (Z.of_N (6*LpN y)+40<=32*p4 P)%Z).
 { intros y Hy. pose proof (lin3e17_law.LpN_Z y) as Lz. rewrite <-p4_eq in Lz. pose proof (lin3e216_room.compare_p4 _ _ Hy).
   assert (40<=p4 P)%Z by (pose proof (lin3e216_room.compare_p4 3 P ltac:(unfold P in *;lia)) as H4;rewrite (p4_eq 3) in H4;change (4^Z.of_nat 3)%Z with 64%Z in H4;lia). lia. }
 assert (Lim:qe+2*p+6<=lin3e714_train.limit P).
 { unfold lin3e714_train.limit. rewrite UPe,Nat.pow_2_r. unfold p in *. rewrite PKe in *. nia. }
 assert (Bn:(lin3e126_foldz.bneedG p<=g1)%N) by lia.
 assert (Bg:lin3e126_foldz.bchkG p g1=true).
 { unfold lin3e126_foldz.bchkG. rewrite W1. rewrite (proj2 (Nat.leb_le 3 p)) by (unfold p;lia). rewrite (proj2 (N.leb_le _ _) Bn). reflexivity. }
 assert (Eb:Z.of_N (g1-lin3e126_foldz.bneedG p)=(Z.of_nat rest-Z.of_N (lin3e126_foldz.bneedG p))%Z) by lia.
 pose proof (SC qe ltac:(lia)) as S1. pose proof (SC (qe+p) ltac:(unfold p in *;lia)) as S2.
 destruct (lin3v07_marg.short_word 9 P p 0 qe c s0 g1 ltac:(unfold rOK;lia) ltac:(unfold P in *;lia) ltac:(unfold P,p in *;lia) Q66 ltac:(lia)
   ltac:(pose proof (L6 (p-1) ltac:(unfold p;lia));lia) (U6 (p-1) ltac:(unfold P,p in *;lia)) Bg ltac:(rewrite Eb;lia) ltac:(clear - Ec;lia) M) as (a & E1 & Ma).
 assert (Rs:lin3e105_skel.rN (g1-lin3e126_foldz.bneedG p)=3).
 { unfold lin3e105_skel.rN. assert (E0:((g1-lin3e126_foldz.bneedG p) mod 4=3)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod,Eb. change (Z.of_N 4) with 4%Z. change (Z.of_N 3) with 3%Z.
     rewrite Zminus_mod,W3. assert (M4z:(Z.of_nat rest mod 4=3)%Z) by (change 4%Z with (Z.of_nat 4);rewrite <-Nat2Z.inj_mod,M4;reflexivity). rewrite M4z. reflexivity. }
   rewrite E0. reflexivity. }
 rewrite Rs in Ma.
 replace (2*PK ka+3) with (p+1) in * by (unfold p;lia).
 pose proof (SC (qe+p+2) ltac:(unfold p in *;lia)) as S3. pose proof (SC (qe+p+2+(p+1)) ltac:(unfold p in *;lia)) as S4. pose proof (SC (qe+p+2+(p+1)+1) ltac:(unfold p in *;lia)) as S5.
 assert (C2:(p4 (P0K ka)<=p4 P)%Z) by lia.
 pose proof (lin3v04_frozen.frozen_entry 9 P (PK ka) true (qe+p+2) 3 a g2) as Fe. cbv zeta in Fe. replace (2*PK ka+3) with (p+1) in Fe by (unfold p;lia).
 destruct (Fe ltac:(unfold rOK;lia) ltac:(unfold P in *;lia) ltac:(unfold P,p in *;lia) ltac:(lia) ltac:(lia)
   ltac:(pose proof (L6 (p+1) ltac:(unfold p;lia));lia) (U6 (p+1) ltac:(unfold P,p in *;lia)) Bc ltac:(lia) ltac:(lia) (conj (or_introl eq_refl) Ma)) as (e & E2 & Me).
 do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ (lin3v07_marg.short_motion _ _ _ _ E1) (lin3i03_meter.vitemVM_ok _ _ _ E2))|]. split.
 - replace (qe+4*PK ka+10) with (qe+p+2+(p+1)+3) by (unfold p;lia). exact Me.
 - intro X. unfold lin3e222_pair.olderGap,g1. rewrite Nat2N.id.
   replace (sizeM ka) with (S (p+1)) by (unfold sizeM,PEof,p;lia).
   rewrite lin3e77_real.WOv_fzB by lia. replace (p+1) with (S p) by lia. rewrite lin3e77_real.WOv_fzB by (unfold p;lia).
   replace (S p) with (2*PK ka+3) by (unfold p;lia). unfold g2.
   change (lin3e136_foldv.itemV (lin3e731_render.Bword (PK ka) (N.of_nat G0)) X) with (fzB (2*PK ka+3) ([S0]^^(N.to_nat (N.of_nat G0)) *> X)). rewrite Nat2N.id. reflexivity.
Qed.

(* ---- the whole range.  d = need - rest; L w = LpN w; edges: the two places per rung where the small register switches (d about 5 L_w: its head digit; d about 2 L_w: the level is finished and the next lower one takes over). *)
Definition need (ka : nat) : Z := Z.of_N (lin3e126_foldz.bneedG (2*PK ka+2)).
Definition offEdge (ka : nat) (d : Z) : Prop := forall w, P0K ka+2<=w ->
 (p4 (P0K ka)+3<=Z.abs (d-5*Z.of_N (LpN w)) /\ p4 (P0K ka)+3<=Z.abs (d-2*Z.of_N (LpN w)))%Z.
Lemma LpN_S w : (Z.of_N (LpN (S w))=4*Z.of_N (LpN w)+1)%Z.
Proof. rewrite !LpN_eq. cbn [lin3k_phi.Lp]. lia. Qed.
Lemma pick (S0 d : Z) w0 : (0<=S0)%Z -> (2*Z.of_N (LpN w0)+S0<d)%Z ->
 (forall w,w0<=w -> (S0+3<=Z.abs (d-2*Z.of_N (LpN w)))%Z) -> forall k, (d<=8*Z.of_N (LpN (w0+k))-S0)%Z ->
 exists w,w0<=w<=w0+k /\ (2*Z.of_N (LpN w)+S0<d<=8*Z.of_N (LpN w)-S0)%Z.
Proof.
 intros SS Lo Ed. induction k as [|k IH];intro Up.
 - exists w0. rewrite Nat.add_0_r in *. split;[clear;lia|split;[exact Lo|exact Up]].
 - pose proof (Ed (w0+S k) ltac:(clear;lia)) as E. destruct (Z_lt_le_dec (2*Z.of_N (LpN (w0+S k))+S0) d) as [C|C].
   + exists (w0+S k). split;[clear;lia|split;[exact C|exact Up]].
   + destruct IH as (w & W1 & W2).
     * replace (w0+S k) with (S (w0+k)) in E,C by (clear;lia). rewrite LpN_S in E,C. clear - E C SS. lia.
     * exists w. split;[clear - W1;lia|exact W2].
Qed.
Lemma poly_BQ w : (Z.of_nat (lin3w58_life.polyL w)+12*Z.of_nat w+13<=BQ w)%Z.
Proof. Local Transparent lin3e111_marg.BQ. unfold lin3w58_life.polyL,lin3e111_marg.BQ. cbv zeta. pose proof (lin3e93_sweep.mf_Z w) as Em. lin3e111_marg.polys w. lia. Qed.
Local Opaque lin3e111_marg.BQ.
Lemma lad_test ka w rest : 3<=ka -> rest mod 4=3 -> P0K ka+2<=w<=2*PK ka -> let d:=(need ka-Z.of_nat rest)%Z in
 (2*Z.of_N (LpN w)+p4 (P0K ka)<d<=8*Z.of_N (LpN w)-p4 (P0K ka))%Z -> (p4 (P0K ka)+3<=Z.abs (d-5*Z.of_N (LpN w)))%Z ->
 lin3xs8_ladfold.ladB (2*PK ka+2) w (N.of_nat rest)=true.
Proof.
 intros K M4 W d Hd H5. destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 destruct (lin3v08_word.short_word_cost ka K) as (_ & _ & W3 & _). fold (need ka) in W3.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (Bw:(BQ w<=p4 (P0K ka))%Z) by (apply lin3e707_cost.small_cost;[lia|rewrite Nat.pow_2_r;nia]).
 pose proof (poly_BQ w) as Po.
 assert (E:(Z.of_N (lin3xs8_ladfold.ladE (2*PK ka+2) w (N.of_nat rest))=8*Z.of_N (LpN w)-d)%Z /\ (lin3e126_foldz.bneedG (2*PK ka+2)<=N.of_nat rest+8*LpN w)%N).
 { unfold lin3xs8_ladfold.ladE. unfold d,need in *. pose proof (lin3e111_conv.p4_pos (P0K ka)). split;lia. }
 destruct E as (E & Nd).
 assert (R3:(lin3xs8_ladfold.ladE (2*PK ka+2) w (N.of_nat rest) mod 4=3)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,E. unfold d. pose proof (Nat.div_mod_eq rest 4) as D. rewrite M4 in D.
   pose proof (Z.div_mod (need ka) 4 ltac:(discriminate)) as D2. rewrite W3 in D2.
   replace (8*Z.of_N (LpN w)-(need ka-Z.of_nat rest))%Z with (3+(2*Z.of_N (LpN w)-need ka/4+Z.of_nat (rest/4))*4)%Z by lia.
   rewrite Z.mod_add by discriminate. reflexivity. }
 unfold lin3xs8_ladfold.ladB. cbv zeta. rewrite R3.
 replace (2<=?w) with true by (symmetry;apply Nat.leb_le;lia). replace (w+2<=?2*PK ka+2) with true by (symmetry;apply Nat.leb_le;lia).
 replace (N.leb (lin3e126_foldz.bneedG (2*PK ka+2)) (N.of_nat rest+8*LpN w)) with true by (symmetry;apply N.leb_le;exact Nd).
 generalize dependent (lin3xs8_ladfold.ladE (2*PK ka+2) w (N.of_nat rest)). intros e E R3. generalize dependent (lin3w58_life.polyL w). intros pol Po.
 clearbody d. clear - Hd H5 Bw Po E.
 replace (N.leb (N.of_nat pol+12*N.of_nat w) (2*e)) with true by (symmetry;apply N.leb_le;lia).
 cbn [andb]. rewrite andb_true_r. apply orb_true_iff. destruct (Z_lt_le_dec d (5*Z.of_N (LpN w))) as [C|C].
 - right. apply andb_true_iff. split;apply N.leb_le;lia.
 - left. apply N.leb_le. lia.
Qed.
(* THE SHORT WORD WITH ANY ROOM: rest from 33 X^2 to 200 X^2, X = 4^PK; the tight law and the room law meet at the need (128/3 X^2) through the ladder. *)
Theorem collide_any ka rest G0 : let XX:=(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))%Z in let d:=(need ka-Z.of_nat rest)%Z in
 3<=ka -> rest mod 4=3 -> (33*XX<=Z.of_nat rest<=200*XX)%Z ->
 (d<= - (p4 (P0K ka)+3) \/ 2*Z.of_N (LpN (P0K ka+2))+p4 (P0K ka)<d)%Z -> offEdge ka d -> lin3f15_child.rearPrice ka G0 ->
 lin3w59_word.shortCollide ka rest G0.
Proof.
 intros XX d K M4 (R1 & R2) Sm Of RP. destruct Sm as [Sm|Sm].
 - apply collide_from_room_sharp;[exact K|exact M4| |exact RP]. fold XX. unfold d,need in Sm. split;[lia|exact R2].
 - destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2). assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
   assert (EX:XX=p4 (2*PK ka)) by (unfold XX;rewrite p4_eq,<-Z.pow_add_r by lia;f_equal;lia).
   pose proof (lin3e111_conv.p4_pos (P0K ka)) as P0.
   assert (C0:(4*p4 (P0K ka)<=XX)%Z) by (rewrite EX,<-lin3e105_skel.p4S';apply lin3e216_room.compare_p4;lia).
   assert (Up:(d<=8*Z.of_N (LpN (P0K ka+2+(2*PK ka-(P0K ka+2))))-p4 (P0K ka))%Z).
   { replace (P0K ka+2+(2*PK ka-(P0K ka+2))) with (2*PK ka) by lia.
     assert (E1:(p4 (S (2*PK ka))=3*Z.of_nat (lin3k_phi.Lp (2*PK ka))+1)%Z) by apply lin3e136_gap.p4_Lp. rewrite lin3e105_skel.p4S',<-EX in E1.
     assert (E2:lin3k_phi.Lp (2*PK ka+1)=4*lin3k_phi.Lp (2*PK ka)+1) by (replace (2*PK ka+1) with (S (2*PK ka)) by lia;reflexivity).
     destruct (lin3w58_band.fzcl_m4 (2*PK ka+2) ltac:(lia)) as (z & Ez & Bz).
       unfold d,need,lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq,Ez. replace (2*PK ka+2-1) with (2*PK ka+1) by lia. rewrite !LpN_eq,E2.
     generalize dependent (lin3k_phi.Lp (2*PK ka)). intros. lia. }
   destruct (pick (p4 (P0K ka)) d (P0K ka+2) ltac:(lia) Sm (fun w H=>proj2 (Of w H)) (2*PK ka-(P0K ka+2)) Up) as (w & W1 & W2).
   assert (W3:P0K ka+2<=w<=2*PK ka) by lia.
   apply (collide_from_ladder ka w rest G0 K ltac:(lia));[|exact RP].
   exact (lad_test ka w rest K M4 W3 W2 (proj1 (Of w (proj1 W3)))).
Qed.
Theorem collide_any_at n q : let ka:=level n in let XX:=(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))%Z in let rest:=lin3w59_word.restOf n q in let d:=(need ka-Z.of_nat rest)%Z in
 rest mod 4=3 -> (33*XX<=Z.of_nat rest<=200*XX)%Z -> (d<= - (p4 (P0K ka)+3) \/ 2*Z.of_N (LpN (P0K ka+2))+p4 (P0K ka)<d)%Z -> offEdge ka d ->
 lin3w59_word.collideAt n q.
Proof. intros ka XX rest d M4 R Sm Of G0 RP _. apply collide_any;[unfold ka,level;lia|exact M4|exact R|exact Sm|exact Of|exact RP]. Qed.
