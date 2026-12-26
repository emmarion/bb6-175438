From L3 Require lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e111_marg lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e222_pair lin3e223_place lin3e35_kap lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e714_train lin3e77_real lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3f15_child lin3v07_zero lin3w58_marg lin3w58_tight lin3w59_word.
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
Theorem collide_from_tight ka rest G0 :
 3<=ka -> lin3w58_tight.tightB (2*PK ka+2) (N.of_nat rest)=true -> lin3f15_child.rearPrice ka G0 ->
 lin3w59_word.shortCollide ka rest G0.
Proof.
 intros K TB (Bc & Wlo & Whi) qe c s0 Ec Q66 Qc M.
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
 destruct (lin3w58_tight.tightB_ok p g1 TB) as (Hp & (Ba & Bb & Bm) & _).
 destruct (lin3w58_tight.tightY_eq p g1 TB) as (TY & _).
 assert (ER:(Z.of_N (lin3w58_tight.tightR p g1)=
   Z.of_N (6*LpN (p+1))-Z.of_N (8*LpN (p-2))-2*Z.of_N (lin3w58_tight.tightE p g1)-20)%Z).
 { unfold lin3w58_tight.tightR. lia. }
 assert (E6:(2*Z.of_N (lin3w58_tight.tightE p g1)<=12*Z.of_N (LpN (p-2)))%Z).
 { rewrite LpN_eq. destruct Bb as [Bb|(_ & Bb)];lia. }
 assert (L64:(Z.of_N (LpN (p+1))=64*Z.of_N (LpN (p-2))+21)%Z).
 { pose proof (lin3e17_law.LpN_Z (p+1)) as A1. pose proof (lin3e17_law.LpN_Z (p-2)) as A2.
   replace (Z.of_nat (S (p+1))) with (Z.of_nat (S (p-2))+3)%Z in A1 by lia.
   rewrite Z.pow_add_r in A1 by lia. change (4^3)%Z with 64%Z in A1. lia. }
 pose proof (L6 (p-2) ltac:(unfold p;lia)) as L6a.
 assert (TR:(BQ (S (S qe)+(p-2))<=Z.of_N (lin3w58_tight.tightR p g1))%Z).
 { pose proof (SC (S (S qe)+(p-2)) ltac:(unfold p in *;lia)) as S1. rewrite ER. lia. }
 assert (EBz:Z.of_N (g2-lin3v07_zero.bnE (p+1))=Z.of_N (N.of_nat G0-lin3e51_wakef.bneed (p+1))) by (rewrite EB;reflexivity).
 pose proof (SC (S (S qe)+(p-2)+2+(p+1)) ltac:(unfold p in *;lia)) as S2.
 pose proof (SC qe ltac:(lia)) as S3. pose proof (SC (qe+2) ltac:(lia)) as S4.
 pose proof (L6 (p-1) ltac:(unfold p;lia)) as L6b.
 assert (Lim:qe+2*p+6<=lin3e714_train.limit P).
 { unfold lin3e714_train.limit. rewrite UPe,Nat.pow_2_r. unfold p in *. rewrite PKe in *. nia. }
 destruct (lin3w58_marg.tight_word 9 P p 0 qe c s0 g1 g2 ltac:(unfold rOK;lia) ltac:(unfold P in *;lia) ltac:(unfold P,p in *;lia)
   Q66 Lim TB Hg2 ltac:(lia) TR ltac:(cbn [Nat.eqb];rewrite EBz;lia) ltac:(lia) ltac:(lia) M) as (a & V & Ma).
 cbn [Nat.eqb lin3e105_skel.flipH] in Ma.
 exists (lin3w58_tight.tightO p g1 g2),(lin3w58_tight.tightL p g1 g2),a.
 split;[exact (lin3w58_tight.tight_motion _ _ _ _ _ V)|]. split.
 - replace (qe+4*PK ka+10) with (S (S qe)+2*p+4) by (unfold p;lia).
   rewrite <-EB. exact Ma.
 - intro X. unfold lin3w58_tight.tightO,lin3e222_pair.olderGap,g1,g2. rewrite !Nat2N.id.
   replace (sizeM ka) with (S (p+1)) by (unfold sizeM,PEof,p;lia).
   rewrite lin3e77_real.WOv_fzB by lia. replace (p+1) with (S p) by lia.
   rewrite lin3e77_real.WOv_fzB by (unfold p;lia). reflexivity.
Qed.
Theorem collide_at n q :
 lin3w58_tight.tightB (2*PK (level n)+2) (N.of_nat (lin3w59_word.restOf n q))=true -> lin3w59_word.collideAt n q.
Proof.
 intros TB G0 RP _. apply collide_from_tight;[unfold level;lia|exact TB|exact RP].
Qed.
