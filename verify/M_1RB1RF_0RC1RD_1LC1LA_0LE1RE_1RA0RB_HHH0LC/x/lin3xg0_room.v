From L3 Require lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e111_marg lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e222_pair lin3e223_place lin3e35_kap lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e714_train lin3e77_real lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3f15_child lin3v07_zero lin3w58_marg lin3w58_tight lin3w59_word lin3e126_foldz lin3e731_render lin3i03_meter lin3v04_frozen lin3v07_marg lin3v08_word lin3e136_foldv.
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
Local Open Scope nat_scope.
(* lin3xg0_room: THE SHORT WORD MET WITH ENOUGH ROOM (K1, u odd): shortCollide from lin3v07_marg.short_word and lin3v04_frozen.frozen_entry, no collision of the two words.
   Twin of lin3w59_bridge.collide_from_tight for a rest over 128/3 X^2 (asked here: 44 X^2 .. 200 X^2, X = 4^PK).  General in the level. *)
Theorem collide_from_room ka rest G0 :
 let XX:=(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))%Z in
 3<=ka -> rest mod 4=3 -> (44*XX<=Z.of_nat rest<=200*XX)%Z -> lin3f15_child.rearPrice ka G0 ->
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
