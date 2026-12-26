From BusyCoq Require BB62 TM.
From L3 Require lin3e671_law lin3ex7_c_w14_facts lin3ex7_c_x56_step lin3ex7_pow lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_y03_num lin3ex7_c_y03_gap lin3ex7_c_y03_level lin3ex7_c_w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation childT := lin3ex7_c_w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Definition kindT (r:RegLevel) : bool := match gS r,gR r,gW r with Three,Low,Paid => true | _,_,_ => false end.
Definition threeT (n0 z:nat) (r:RegLevel) : bool := (Z.of_nat z<=?1000000)%Z &&& let k:=level (S n0) in
 kindT r &&& Nat.eqb (k mod 4) 0 &&& (gC r mod 4=?3)%Z &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z
 &&& ogapT k (gC r) &&& cutE (direct k (scaleT k) 0) (row 0 r) (callZ r+2)%Z (scaleT k).
Section Occ.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (lin3e223_place.upperP k).
Theorem three_occ_level : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> threeT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\
  childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (6*P+18) (3*PK k+8) (resOf n) dst /\
  handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (6*P+18) (3*PK k+8).
Proof.
 intros Start Nx H. unfold threeT in H. apply both in H. destruct H as (Zc & H). apply Z.leb_le in Zc. cbv zeta in H.
 apply both in H. destruct H as (H & Ex). apply both in H. destruct H as (H & Ng). apply both in H. destruct H as (H & Ct). apply both in H. destruct H as (H & T).
 apply both in H. destruct H as (H & Dn). apply both in H. destruct H as (H & Q4). apply both in H. destruct H as (H & M3). apply both in H. destruct H as (H & M).
 apply Nat.eqb_eq in M. apply Z.leb_le in Dn,Q4.
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (C12:12<=C) by (clear - Big;lia).
 pose proof (mod_date k r 3 V M3) as Cm. assert (Cq4:C+4<=q) by (clear - V VQ Q4;lia).
 unfold kindT in H. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);try discriminate H.
 cbn [stopP rootP] in SP,RP. cbv zeta in SP,RP. rewrite cut_e in Ex.
 exact (lin3ex7_c_x56_step.child_level_step_three_occ3 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) RP (ogap_ok k (gC r) K Pk V Ng) Pk C12 Cq4 Cm EX EF Rw Ex Ct Dn Fl Start Nx).
Qed.
Theorem three_occ_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> threeT n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. destruct (three_occ_level Start Nx H) as (dst & Run & Out & Hand). exists dst. split;[exact Run|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact Out|exact Hand].
Qed.
End Occ.
End WidthS.
