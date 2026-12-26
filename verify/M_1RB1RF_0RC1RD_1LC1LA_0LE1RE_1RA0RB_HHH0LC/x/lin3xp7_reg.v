From BusyCoq Require BB62 TM.
From L3 Require lin3xp7_gone lin3xp7_face lin3xh1_reg lin3ex4_pass lin3w48_c_w12_level lin3xo1_reg lin3xm8_reg lin3i22_rear lin3v05_end lin3x32_frame lin3e671_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3y03_num lin3y03_level lin3xh0_reg.
Local Open Scope nat_scope.
(* lin3xp7_reg: CHECKER BRANCH for a pinch or fold level whose root is OCCUPIED with a High contact (kind High: charge 15A/X in 120..240) at a root date 3 mod 4 and row two Paid,
   for every stop of lin3ex4_pass.stopR, when the carry finds marker 0 of row two GONE (lin3xp7_gone.goneTwoT at the added date F+1; toll there paid or not).
   n0 = level - 5, z = level - 7; inside, every test takes the LEVEL VALUE.  One level step; nothing here says that the machine never halts. *)
Definition highGoneT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 lin3xh1_reg.isHigh r &&& lin3ex4_pass.stopR k (gS r) &&& (gC r mod 4=?3)%Z &&& lin3xp7_gone.goneTwoT k (callZ r+1)%Z (scaleT k) &&& commonT n0 z r.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem high_gone_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> highGoneT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold highGoneT in H. cbv zeta in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & G). apply both in H. destruct H as (H & D). apply both in H. destruct H as (B & R).
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & _ & _ & _) & P & SP & RP & EX & EF & Rw & Fl).
 destruct (lin3ex4_pass.stop_pass n0 z (gS r) Kz Z1 P R SP) as (M & fr & qe & h & LP & Sz).
 unfold lin3xh1_reg.isHigh in B. unfold rowsP in Rw. destruct (gR r);try discriminate B. destruct (gW r);try discriminate B. cbn [rootP] in RP.
 exact (lin3xp7_face.occ_three_highZ n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 (cap_ok z Zb0) P EX EF Fl LP Sz Start Nx (mod_date _ r 3 V D) RP Rw G).
Qed.
Lemma gone_route n0 z r : highGoneT n0 z r=true -> level (S n0) mod 4<>0.
Proof.
 intros H E. unfold highGoneT in H. cbv zeta in H. do 3 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H).
 unfold lin3ex4_pass.stopR in H. rewrite E in H. discriminate H.
Qed.
(* over ANY old checker of the merged table type *)
Definition goneOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if highGoneT n0 z r then true else old n0 z t | _ => old n0 z t end.
Theorem gone_over_level old : lin3xm8_reg.regSound old -> lin3xm8_reg.regSound (goneOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold goneOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (highGoneT n0 z r) eqn:E;[exact (high_gone_level n0 z r src Start Nx E)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem gone_over_line old : lin3xm8_reg.kidSound old -> lin3xm8_reg.kidSound (goneOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold goneOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (highGoneT n0 z r) eqn:E;[destruct (gone_route n0 z r E M)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem gone_over_keep old n0 z t : old n0 z t=true -> goneOver old n0 z t=true.
Proof. intro H. unfold goneOver. destruct t as [r|r|r];try exact H. destruct (highGoneT n0 z r);[reflexivity|exact H]. Qed.
(* over the widest checker, lin3xo1_reg.allR5 *)
Definition allR6 : nat->nat->anyLevel->bool := goneOver lin3xo1_reg.allR5.
Theorem all_levelR6 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR6 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. exact (gone_over_level _ lin3xo1_reg.all_levelR5 n0 z t src). Qed.
Theorem all_lineR6 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR6 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. exact (gone_over_line _ lin3xo1_reg.all_lineR5 n0 z t src). Qed.
Theorem keep_allR5 n0 z t : lin3xo1_reg.allR5 n0 z t=true -> allR6 n0 z t=true.
Proof. exact (gone_over_keep _ n0 z t). Qed.
Theorem keep_highGone n0 z r : highGoneT n0 z r=true -> allR6 n0 z (Reg r)=true.
Proof. intro H. unfold allR6,goneOver. rewrite H. reflexivity. Qed.
