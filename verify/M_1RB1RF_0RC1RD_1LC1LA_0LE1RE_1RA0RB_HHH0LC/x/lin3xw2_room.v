From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d18_late lin3e111_conv lin3k_phi lin3e0_fastphi lin3e98_frz0 lin3e136_gap lin3w58_band lin3v08_word lin3w58_life lin3e105_skel.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e111_marg lin3xs6_z_e714_reserve lin3e714_train lin3e17_law lin3e216_room lin3e213_train lin3e222_pair lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e77_real lin3e126_foldz lin3f15_child lin3v07_zero lin3xs8_ladder.
From L3 Require Import lin3e221_loop lin3e20_zone lin3m2_ahalf lin3b1_jump lin3e0_fastphi lin3e213_pair lin3e222_pair lin3e223_place lin3e35_kap lin3e93_sweep.
From L3 Require Import lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e213_train lin3e216_room lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
From L3 Require lin3xt6_core lin3xs8_ladfold lin3xw2_fold lin3xw2_marg lin3xw2_kfold lin3xw2_kmarg.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation BQ := lin3e111_marg.BQ.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Local Notation StepB := lin3xt6_core.StepB.
Local Opaque BQ p4.
(* lin3xw2_room: THE SHORT WORD WITH TOO LITTLE ROOM, one number condition for both sides.  X = 4^PK, p = 2 PK + 2, b = true: register on K1, need bneedG p (128/3 X^2);  b = false: on KE, need bnE p (512/3 X^2).
   rungOK    : d = need - rest is on some rung w: 2 L_w < d <= 8 L_w and d not 5 L_w, each up to 4^P0K.
   rung_read : then the register passes the short word AND the older word behind it, in both step relations; exit KV, digit x, residue of the older word's gap, and the size of lin3ya5_route.quadP.
   rung_any  : every d from 2 L_(P0K+2) up to 8 L_top is on a rung, outside the two thin strips per rung (lin3xs8_ladder.offEdge).
   Level a variable; no route is named.  Mentions rOK and margin (base without a level cap).  Not a statement that the machine never halts. *)
Definition needB (b : bool) p : N := if b then lin3e126_foldz.bneedG p else lin3v07_zero.bnE p.
Definition topB (b : bool) p : nat := if b then p-1 else p.
Definition testB (b : bool) p w (g : N) : bool := if b then lin3xw2_kfold.kB p w g else lin3xw2_fold.keB p w g.
Definition short_d ka b (rest : nat) : Z := (Z.of_N (needB b (2*PK ka+2))-Z.of_nat rest)%Z.
Definition rungOK ka b (rest : nat) : Prop := rest mod 4=3 /\ exists w,P0K ka+2<=w<=topB b (2*PK ka+2) /\ let d:=short_d ka b rest in
 (2*Z.of_N (LpN w)+p4 (P0K ka)<d<=8*Z.of_N (LpN w)-p4 (P0K ka))%Z /\ (p4 (P0K ka)+3<=Z.abs (d-5*Z.of_N (LpN w)))%Z.
Lemma rung_test ka b w rest : 3<=ka -> rest mod 4=3 -> P0K ka+2<=w<=topB b (2*PK ka+2) -> let d:=short_d ka b rest in
 (2*Z.of_N (LpN w)+p4 (P0K ka)<d<=8*Z.of_N (LpN w)-p4 (P0K ka))%Z -> (p4 (P0K ka)+3<=Z.abs (d-5*Z.of_N (LpN w)))%Z ->
 testB b (2*PK ka+2) w (N.of_nat rest)=true /\ (Z.of_N (N.of_nat rest+8*LpN w-needB b (2*PK ka+2))=8*Z.of_N (LpN w)-d)%Z.
Proof.
 intros K M4 W d Hd H5. destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 destruct (lin3v08_word.short_word_cost ka K) as (_ & _ & N1 & _ & N2).
 assert (Nm:(Z.of_N (needB b (2*PK ka+2)) mod 4=0)%Z) by (destruct b;[exact N1|exact N2]). clear N1 N2.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (W0:2<=w /\ w<=2*PK ka+2 /\ (b=true -> S w<=2*PK ka+2)) by (unfold topB in W;destruct b;repeat split;try (intros;discriminate);lia).
 assert (Bw:(BQ w<=p4 (P0K ka))%Z) by (apply lin3e707_cost.small_cost;[lia|rewrite Nat.pow_2_r;nia]).
 pose proof (lin3xs8_ladder.poly_BQ w) as Po. pose proof (lin3e111_conv.p4_pos (P0K ka)) as PP.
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
Theorem rung_read r ka b x q s rest G0 : let p:=2*PK ka+2 in let Y:=p4 (upperP ka) in
 x<=1 -> rOK r -> 3<=ka -> rungOK ka b rest -> lin3f15_child.rearPrice ka G0 -> 64<=q -> q+2*p+8<=lin3e707_train.ceiling ka ->
 (if b then margin r Y K1 (1-x) q 0 s else margin r Y KE x q 0 s) ->
 exists obj len a,StepB s obj len a /\ margin r Y KV x (q+2*p+6+(if b then 1-x else 1)) (rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))) a /\
  forall Z,obj Z=WOv (2*PK ka+3) *> [S0]^^rest *> lin3e222_pair.olderGap ka G0 Z.
Proof.
 intros p Y X1 R0 K (M4 & w & W & Hd & H5) (Bc & Wlo & Whi) Q64 Qc M. cbv zeta in Hd,H5.
 destruct (rung_test ka b w rest K M4 W Hd H5) as (TB & Ee). fold p in TB,Ee,W.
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
 assert (SC:forall y,y<=q+2*p+8 -> (BQ y<=p4 (P0K ka))%Z).
 { intros y Hy. apply lin3e707_cost.small_cost;[lia|rewrite Ce;lia]. }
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
 assert (Eb1:(p4 (P0K ka)<=Z.of_N e<=6*Z.of_N (LpN w)-p4 (P0K ka))%Z) by lia.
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
Theorem rung_any ka b rest : let d:=short_d ka b rest in 3<=ka -> rest mod 4=3 ->
 (2*Z.of_N (LpN (P0K ka+2))+p4 (P0K ka)<d<=8*Z.of_N (LpN (topB b (2*PK ka+2)))-p4 (P0K ka))%Z -> lin3xs8_ladder.offEdge ka d -> rungOK ka b rest.
Proof.
 intros d K M4 (Lo & Up) Of. split;[exact M4|]. destruct (lin3e707_token.large_scale ka K) as (Big & _). assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (T:P0K ka+2<=topB b (2*PK ka+2)) by (unfold topB;destruct b;lia).
 pose proof (lin3e111_conv.p4_pos (P0K ka)) as P0.
 destruct (lin3xs8_ladder.pick (p4 (P0K ka)) d (P0K ka+2) ltac:(lia) Lo (fun w H=>proj2 (Of w H)) (topB b (2*PK ka+2)-(P0K ka+2))) as (w & W1 & W2).
 { replace (P0K ka+2+(topB b (2*PK ka+2)-(P0K ka+2))) with (topB b (2*PK ka+2)) by lia. exact Up. }
 exists w. split;[lia|]. split;[exact W2|exact (proj1 (Of w (proj1 W1)))].
Qed.
(* THE SAME IN UNITS OF X^2, X^2 = 4^(2 PK): U = 1 on K1, 4 on KE.  rungCuts: the cuts in sixteenths of U, five rungs with both head digits (0, 16, 32, 36, 40, 41, 42, 42 1/4, 42 1/2, 42 9/16, 42 5/8; the need is 42 2/3).
   bandsB: rest / X^2 between two neighbouring cuts, a hundredth inside. *)
Definition unitB (b:bool) : Z := if b then 1 else 4.
Definition rungCuts : list (Z*Z) := [(0,256);(256,512);(512,576);(576,640);(640,656);(656,672);(672,676);(676,680);(680,681);(681,682)]%Z.
Definition bandsB b (XX r:Z) : Prop := exists lo hi,In (lo,hi) rungCuts /\ (25*lo*unitB b*XX+4*XX<=400*r<=25*hi*unitB b*XX-4*XX)%Z.
Theorem rung_bands ka b rest : 3<=ka -> rest mod 4=3 -> bandsB b (4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka)) (Z.of_nat rest) -> rungOK ka b rest.
Proof.
 intros K M4 Bd. split;[exact M4|]. destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2). assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 set (XX:=(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))%Z) in *.
 assert (EX:XX=p4 (2*PK ka)) by (unfold XX;rewrite p4_eq,<-Z.pow_add_r by lia;f_equal;lia).
 pose proof (lin3e111_conv.p4_pos (P0K ka)) as P0.
 assert (Hg:(1048576*p4 (P0K ka)<=XX)%Z).
 { rewrite EX,!p4_eq. replace (Z.of_nat (2*PK ka))%Z with (Z.of_nat (P0K ka)+(10+Z.of_nat (2*PK ka-P0K ka-10)))%Z by lia. rewrite !Z.pow_add_r by lia.
   change (4^10)%Z with 1048576%Z. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*PK ka-P0K ka-10)) ltac:(lia) ltac:(lia)). nia. }
 assert (Ps:(Z.of_nat (5*(2*PK ka+2))<=p4 (P0K ka))%Z).
 { pose proof (lin3xs8_ladder.poly_BQ (2*PK ka+2)) as Po. assert ((BQ (2*PK ka+2)<=p4 (P0K ka))%Z) by (apply lin3e707_cost.small_cost;[lia|rewrite Nat.pow_2_r;nia]). lia. }
 set (top:=topB b (2*PK ka+2)) in *. assert (T:P0K ka+6<=top) by (unfold top,topB;destruct b;lia).
 assert (L0:(3*Z.of_N (LpN top)+1=16*unitB b*XX)%Z).
 { pose proof (lin3e17_law.LpN_Z top) as Lz. rewrite EX,p4_eq. unfold unitB,top,topB in *. destruct b.
   - replace (Z.of_nat (S (2*PK ka+2-1))) with (2+Z.of_nat (2*PK ka))%Z in Lz by lia. rewrite Z.pow_add_r in Lz by lia. change (4^2)%Z with 16%Z in Lz. lia.
   - replace (Z.of_nat (S (2*PK ka+2))) with (3+Z.of_nat (2*PK ka))%Z in Lz by lia. rewrite Z.pow_add_r in Lz by lia. change (4^3)%Z with 64%Z in Lz. lia. }
 assert (L1:(Z.of_N (LpN top)=4*Z.of_N (LpN (top-1))+1)%Z) by (replace top with (S (top-1)) at 1 by lia;apply lin3xs8_ladder.LpN_S).
 assert (L2:(Z.of_N (LpN (top-1))=4*Z.of_N (LpN (top-2))+1)%Z) by (replace (top-1) with (S (top-2)) by lia;apply lin3xs8_ladder.LpN_S).
 assert (Nd:(8*Z.of_N (LpN top)-5*Z.of_nat (2*PK ka+2)-12<=Z.of_N (needB b (2*PK ka+2))<=8*Z.of_N (LpN top)+1)%Z).
 { destruct (lin3w58_band.fzcl_m4 (2*PK ka+2) ltac:(lia)) as (z & Ez & Bz). unfold needB,top,topB. destruct b.
   - unfold lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq,Ez. rewrite !LpN_eq. pose proof (lin3d18_late.Lp_ge (2*PK ka+2-1)). lia.
   - pose proof (lin3e98_frz0.frz_room0 (2*PK ka+2)) as R0. rewrite <-lin3e51_wakef.fzcl_eq,Ez in R0. unfold lin3v07_zero.bnE. rewrite LpN_eq. pose proof (lin3d18_late.Lp_ge (2*PK ka+2)). lia. }
 assert (L3:(Z.of_N (LpN (top-2))=4*Z.of_N (LpN (top-3))+1)%Z) by (replace (top-2) with (S (top-3)) by lia;apply lin3xs8_ladder.LpN_S).
 assert (L4:(Z.of_N (LpN (top-3))=4*Z.of_N (LpN (top-4))+1)%Z) by (replace (top-3) with (S (top-4)) by lia;apply lin3xs8_ladder.LpN_S).
 assert (Ub:unitB b=1%Z \/ unitB b=4%Z) by (unfold unitB;destruct b;auto).
 unfold short_d. cbv zeta. fold top. destruct Bd as (lo & hi & I & Bd).
 generalize dependent (unitB b). generalize dependent (needB b (2*PK ka+2)). intros nd Nd U Bd L0 Ub.
 clearbody XX top. clear B1 B2 EX.
 cbn [In rungCuts] in I. destruct I as [I|[I|[I|[I|[I|[I|[I|[I|[I|[I|[]]]]]]]]]]];injection I as <- <-;
 [exists top|exists top|exists (top-1)|exists (top-1)|exists (top-2)|exists (top-2)|exists (top-3)|exists (top-3)|exists (top-4)|exists (top-4)];(split;[lia|]);destruct Ub as [->| ->];split;lia.
Qed.
