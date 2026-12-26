From BusyCoq Require BB62 TM.
From L3 Require lin3xt7_root lin3exv_reg lin3exv_face lin3ex4_reg lin3ex4_root lin3ex4_pass lin3x05_shape lin3xo5_root lin3w23_marker lin3w48_c_w12_level lin3w54_wfast lin3xm8_reg lin3i22_rear lin3v05_end lin3x32_frame lin3e671_law lin3e668_law lin3e83_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3y03_num lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
From L3 Require Import lin3xh0_reg.
(* lin3xt7_reg (worker STRIPS): regular checkers whose root test has NO inner edge.
   occAnyT  : occupied root at C = 3 mod 4, row two Paid, pinch or fold: the root test is only "contact under 4 X" (lin3xt7_root.rootOccT);
              the label Low / Mid / High is not read.  Strips 112/60..281/150 X and 2..301/150 X are gone at C = 3 (exact edges: occ_tri).
              Contains lin3exv_reg.occThreeT (keep_occ_three).
   fullRootT: root First, FirstOdd or Extra, row two Paid, pinch or fold: the root test is only "toll paid at (C+1)/2" (lin3xt7_root.rootFullT);
              which of rootFirst / not rootFirst holds is not tested.  The FirstOdd / Extra strip (AP at C/2; 0.000056 bit at 280) is gone.
              Contains lin3ex4_reg.prodT on those labels (keep_prod_full).
   stripOver old: both over any sound checker. *)
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Local Notation stepTo n0 z src := (exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst).

Definition commonR (n0 z:nat) (rt:bool) (r:RegLevel) : bool :=
 let k:=level (S n0) in sizeT k z r &&& stopT k (gS r) (gQ r) &&& rt &&& rowsT k z r.

Lemma parts_R n0 z r rt (Pr:Prop) : ((7<=level (S n0)) -> rt=true -> Z.of_nat (rootDate (level (S n0)))=gC r /\ (64<=pK (level (S n0)))%Z /\ Pr) -> commonR n0 z rt r=true ->
 (level (S n0)=z+7 /\ 1<=z /\ (Z.of_nat z+16<=1000000)%Z) /\ (Z.of_nat (rootDate (level (S n0)))=gC r /\ Z.of_nat (lastTurn (level (S n0)))=gQ r /\
  rootDate (level (S n0))+3<=lastTurn (level (S n0)) /\ 2*(8*level (S n0)+64)<=rootDate (level (S n0))) /\ (64<=pK (level (S n0)))%Z /\ stopP (level (S n0)) (gS r) /\ Pr /\
 pK (level (S n0))=scaleT (level (S n0)) /\ Z.of_nat (finalK (level (S n0)))=callZ r /\ rowsP n0 z r /\ lin3w48_c_w12_level.fronts (row 2 r) (above z r) z=lin3f27_link.F1.
Proof.
 intros Ro0 H. unfold commonR in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (Sz & St).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=level (S n0)) by (clear - Sz;lia).
 destruct (stop_ok _ (gS r) (gQ r) K St) as (VQ & SP). destruct (Ro0 K Ro) as (V & P & RP).
 split;[exact (conj Sz (conj A5 A4))|]. split;[split;[exact V|split;[exact VQ|split;[clear - V VQ A2;lia|clear - V A3;lia]]]|]. split;[exact P|]. split;[exact SP|]. split;[exact RP|].
 split;[exact (scale_ok _)|]. split;[exact (final_ok _ (gC r) ltac:(clear - A3;lia) V)|].
 unfold rowsT in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Fr & Rw). split;[|exact (front_ok _ _ _ Fr)].
 unfold rowsP. destruct (gW r);[|apply both in Rw;destruct Rw as (Rw & R2);apply both in Rw;destruct Rw as (R0 & R1);rewrite paid_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite odd_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite low_eq in R1| |apply both in Rw;destruct Rw as (R1 & R2);rewrite cut_e in R1].
 - rewrite <-level_eq. exact Rw.
 - rewrite <-rest_eq. apply Z.leb_le in R0. exact (conj R1 (conj R2 R0)).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-lin3w54_wfast.levelE_eq. exact Rw.
 - rewrite <-restU_eq. exact (conj R1 R2).
Qed.

Definition paidW (r:RegLevel) : bool := match gW r with Paid => true | _ => false end.
Lemma paid_w r : paidW r=true -> gW r=Paid. Proof. unfold paidW. destruct (gW r);try discriminate. reflexivity. Qed.

(* ---------- occupied root at C = 3 mod 4, any of Low / Mid / High ---------- *)
Definition occAnyT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 paidW r &&& lin3ex4_pass.stopR k (gS r) &&& (gC r mod 4=?3)%Z &&& commonR n0 z (lin3xt7_root.rootOccT k (gC r)) r.

Theorem occ_any_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> occAnyT n0 z r=true -> stepTo n0 z src.
Proof.
 intros Start Nx H. unfold occAnyT in H. cbv zeta in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & D). apply both in H. destruct H as (B & R).
 destruct (parts_R n0 z r _ _ (fun K E => lin3xt7_root.root_occ_ok _ (gC r) K E) T) as ((Kz & Z1 & Zb0) & (V & _ & _ & _) & P & SP & RP & EX & EF & Rw & Fl).
 destruct (lin3ex4_pass.stop_pass n0 z (gS r) Kz Z1 P R SP) as (M & fr & qe & h & LP & Sz).
 unfold rowsP in Rw. pose proof (mod_date _ r 3 V D) as M3.
 assert (K:7<=level (S n0)) by (clear - Kz;lia).
 pose proof (paid_w r B) as W. rewrite W in Rw.
 destruct (lin3w48_c_w12_level.row2 _ z _ _ _ _ _ _ K Kz EX EF Rw) as (_ & Tl & _).
 pose proof (lin3w23_marker.last_marker _ K P) as Lq.
 assert (Rt:lin3x05_cross.occRoot (level (S n0))).
 { destruct RP as [RP|[RP|RP]];cbn [rootP] in RP.
   - exact (lin3x05_shape.occ_root_low (S n0) z Kz M3 RP Tl Lq).
   - exact (lin3x05_shape.occ_root_middle (S n0) z Kz M3 RP Tl Lq).
   - exact (lin3xo5_root.occ_root_high (S n0) z Kz M3 RP Tl Lq). }
 exact (lin3exv_face.occ_three_all n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 (cap_ok z Zb0) EX EF Fl LP Sz Start Nx M3 Rt Rw).
Qed.

Lemma stopR_route k s : lin3ex4_pass.stopR k s=true -> k mod 4<>0.
Proof. intros H E. unfold lin3ex4_pass.stopR in H. rewrite E in H. discriminate H. Qed.

Lemma occ_any_route n0 z r : occAnyT n0 z r=true -> level (S n0) mod 4<>0.
Proof. intro H. unfold occAnyT in H. cbv zeta in H. do 2 (apply both in H;destruct H as (H & _)). apply both in H. exact (stopR_route _ _ (proj2 H)). Qed.

Lemma odd_of_mod3 C : (C mod 4=?3)%Z=true -> Z.odd C=true.
Proof.
 intro D. apply Z.eqb_eq in D. rewrite (Z.div_mod C 4) by lia. rewrite D.
 replace (4*(C/4)+3)%Z with (3+2*(2*(C/4)))%Z by ring. rewrite Z.odd_add_mul_2. reflexivity.
Qed.

Theorem keep_occ_three n0 z r : lin3exv_reg.occThreeT n0 z r=true -> occAnyT n0 z r=true.
Proof.
 intro H. unfold lin3exv_reg.occThreeT in H. cbv zeta in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & D). apply both in H. destruct H as (B & R).
 unfold occAnyT,commonR. cbv zeta. unfold commonT in T. cbv zeta in T. apply both in T. destruct T as (T & Rw). apply both in T. destruct T as (T & Ro). apply both in T. destruct T as (Sz & St).
 unfold lin3exv_reg.isOcc in B. assert (Rk:gR r=Low \/ gR r=Mid \/ gR r=High) by (destruct (gR r);try discriminate B;auto).
 rewrite (lin3xt7_root.keep_occ _ _ (gR r) Rk (odd_of_mod3 _ D) Ro).
 assert (P:paidW r=true) by (unfold paidW;destruct (gR r),(gW r);try discriminate B;reflexivity).
 rewrite P,R,D,Sz,St,Rw. reflexivity.
Qed.

(* ---------- First, FirstOdd or Extra: one root test ---------- *)
Definition fullRootT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 paidW r &&& lin3ex4_pass.stopR k (gS r) &&& commonR n0 z (lin3xt7_root.rootFullT k (gC r)) r.

Theorem full_root_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> fullRootT n0 z r=true -> stepTo n0 z src.
Proof.
 intros Start Nx H. unfold fullRootT in H. cbv zeta in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (B & R).
 destruct (parts_R n0 z r _ _ (fun K E => lin3xt7_root.root_full_ok _ (gC r) K E) T) as ((Kz & Z1 & Zb0) & (V & _ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (cap_ok z Zb0) as Zb. pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 destruct (lin3ex4_pass.stop_pass n0 z (gS r) Kz Z1 P R SP) as (M & fr & qe & h & LP & Sz).
 unfold rowsP in Rw. pose proof (paid_w r B) as W. rewrite W in Rw.
 destruct RP as [RP|RP];cbn [rootP] in RP;cbv zeta in RP.
 - exact (lin3ex4_root.first_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq Rw).
 - exact (lin3ex4_root.extra_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx (proj1 RP) (proj2 RP) Rw).
Qed.

Lemma full_root_route n0 z r : fullRootT n0 z r=true -> level (S n0) mod 4<>0.
Proof. intro H. unfold fullRootT in H. cbv zeta in H. apply both in H. destruct H as (H & _). apply both in H. exact (stopR_route _ _ (proj2 H)). Qed.

Theorem keep_prod_full n0 z r : (gR r=First \/ gR r=FirstOdd \/ gR r=Extra) -> gW r=Paid -> lin3ex4_reg.prodT n0 z r=true -> fullRootT n0 z r=true.
Proof.
 intros Rk W H. unfold lin3ex4_reg.prodT in H. cbv zeta in H. apply both in H. destruct H as (H & _). apply both in H. destruct H as (H & T). apply both in H. destruct H as (R & _).
 unfold fullRootT,commonR. cbv zeta. unfold commonT in T. cbv zeta in T. apply both in T. destruct T as (T & Rw). apply both in T. destruct T as (T & Ro). apply both in T. destruct T as (Sz & St).
 rewrite (lin3xt7_root.keep_full _ _ (gR r) Rk Ro).
 assert (P:paidW r=true) by (unfold paidW;rewrite W;reflexivity).
 rewrite P,R,Sz,St,Rw. reflexivity.
Qed.

(* ---------- the combinator ---------- *)
Definition stripOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if occAnyT n0 z r then true else if fullRootT n0 z r then true else old n0 z t | _ => old n0 z t end.

Theorem strip_over_level old : lin3xm8_reg.regSound old -> lin3xm8_reg.regSound (stripOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold stripOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (occAnyT n0 z r) eqn:E;[exact (occ_any_level n0 z r src Start Nx E)|].
 destruct (fullRootT n0 z r) eqn:E1;[exact (full_root_level n0 z r src Start Nx E1)|exact (Old _ _ _ src Start Nx H M)].
Qed.

Theorem strip_over_line old : lin3xm8_reg.kidSound old -> lin3xm8_reg.kidSound (stripOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold stripOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (occAnyT n0 z r) eqn:E;[destruct (occ_any_route n0 z r E M)|].
 destruct (fullRootT n0 z r) eqn:E1;[destruct (full_root_route n0 z r E1 M)|exact (Old _ _ _ src Start Nx H M)].
Qed.

Theorem strip_over_keep old n0 z t : old n0 z t=true -> stripOver old n0 z t=true.
Proof. intro H. unfold stripOver. destruct t as [r|r|r];try exact H. destruct (occAnyT n0 z r);[reflexivity|]. destruct (fullRootT n0 z r);[reflexivity|exact H]. Qed.
