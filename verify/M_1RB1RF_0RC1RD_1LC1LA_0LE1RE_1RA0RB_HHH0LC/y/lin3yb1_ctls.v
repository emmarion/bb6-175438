(* lin3yb1_ctls (stage lin3yb1): CONTROLS, proved: the real line levels 97 (ordinary root) and 133 (ordinary root) are in NO root gap and in NO rows gap of lin3yb1_line, at the level's own numbers.
   From their stored records (lin3exe_line97.r97, lin3ex6u_line133.r133) through lin3yb1_ctl.out_of_gaps.  No new level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb1_ctl lin3yb1_root lin3yb1_line lin3exe_line97 lin3ex6u_line133 lin3xg2_level lin3xg2_root lin3xe5_level lin3w48_c_y01g_num lin3x03_mid lin3h92_meter lin3xg8_line lin3xg8_reg lin3ex6u_fast.
From Coq Require Import List Arith ZArith Bool Lia.
From L3 Require Import lin3e221_loop lin3y01h_cap lin3w48_fast lin3ex6u_base.
Local Open Scope Z_scope.
Definition ctlT (N:nat) (r:LineLevel) : bool :=
 lin3w48_c_y01g_num.turnT (level N) (lQ r) &&& (0<=?lM r) &&& (4*lM r+12+Z.of_nat (lT r)<?lQ r) &&& lin3xe5_level.rootT32 N r &&& lin3yb1_ctl.datesT (level N) (lM r) (lU r::datesZ (N-2) (lCut r)).
Theorem ctl_sound N r : (9<=level N)%nat -> lR r=Ordinary -> ctlT N r=true -> ~lin3yb1_root.rootGap (level N) /\ ~lin3yb1_line.rowsGapL (level N).
Proof.
 intros K O T. unfold ctlT in T. repeat rewrite lazy_and in T. destruct T as ((((A & B) & C) & D) & E). apply Z.leb_le in B. apply Z.ltb_lt in C.
 pose proof (proj2 (lin3w48_c_y01g_num.turn_ok _ _ A)) as Q. assert (M:Z.of_nat (Z.to_nat (lM r))=lM r) by (apply Z2Nat.id;exact B).
 apply (lin3yb1_ctl.out_of_gaps N r (Z.to_nat (lM r)) (lU r::datesZ (N-2) (lCut r)) K O);[|rewrite M;exact E].
 apply (lin3xg2_root.root32_sound N r (Z.to_nat (lM r)) ltac:(lia) M);[|exact D]. unfold lin3xg2_level.startAt. rewrite O. unfold lin3x03_mid.cutDate. lia.
Qed.
(* the same check with the fast arithmetic of lin3xg8 *)
Definition rowQ (k:nat) (X:Z) (e:lin3w48_fast.ent) (u d:Z) : bool :=
 (9<=?u) &&& (u<=?d) &&& lin3xg8_line.q_ex6u_fast_tightE e (u-1) (5+2*idx u) X &&& (if u=?d then true else lin3xg8_line.q_ex6u_fast_highLE e u (u/2) X &&& (32*Z.of_nat k+1609<=?u)).
Lemma row_q k X e u d : rowQ k X e u d=lin3yb1_ctl.rowTest k X e u d.
Proof. unfold rowQ,lin3yb1_ctl.rowTest. rewrite lin3xg8_line.q_ex6u_fast_tightE_ok,lin3xg8_line.q_ex6u_fast_highLE_ok. reflexivity. Qed.
Definition datesQ (k:nat) (mZ:Z) (L:list Z) : bool :=
 let X:=lin3w48_c_y01g_num.scaleZ k in let tb:=lin3xg8_reg.q_w48_fast_table k X (k-4) in let g:=lin3xg8_reg.q_w48_fast_getE k X tb in let f:=fun i=>List.nth i L 0 in
 allZ (fun i=>rowQ k X (g i) (f i) (match i with O => mZ+1 | S j => idx (f j) end)) (List.seq 0 (k-4)) &&& (0<=?mZ) &&& (f 0%nat<?mZ) &&& (f (k-7)%nat=?838) &&& (f (k-6)%nat=?207) &&& (f (k-5)%nat=?49).
Lemma dates_q k mZ L : datesQ k mZ L=lin3yb1_ctl.datesT k mZ L.
Proof.
 unfold datesQ,lin3yb1_ctl.datesT. cbv zeta. rewrite lin3xg8_reg.q_w48_fast_table_ok.
 match goal with |- context [allZ ?a (List.seq 0 (k-4))] => match goal with |- _=(if (if (if (if (if allZ ?b _ then _ else _) then _ else _) then _ else _) then _ else _) then _ else _) =>
  rewrite (lin3ex6u_fast.all_l a b) by (intro i;rewrite lin3xg8_reg.q_w48_fast_getE_ok;apply row_q) end end. reflexivity.
Qed.
Definition ctlQ (N:nat) (r:LineLevel) : bool :=
 lin3xg8_line.q_w48_c_y01g_num_turnT (level N) (lQ r) &&& (0<=?lM r) &&& (4*lM r+12+Z.of_nat (lT r)<?lQ r) &&& lin3xg8_line.q_xe5_level_rootT32 N r &&& datesQ (level N) (lM r) (lU r::datesZ (N-2) (lCut r)).
Lemma ctl_q N r : ctlQ N r=ctlT N r.
Proof. unfold ctlQ,ctlT. rewrite lin3xg8_line.q_w48_c_y01g_num_turnT_ok,lin3xg8_line.q_xe5_level_rootT32_ok,dates_q. reflexivity. Qed.
Lemma t97 : ctlQ 93 lin3exe_line97.r97=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem out97 : ~lin3yb1_root.rootGap 97 /\ ~lin3yb1_line.rowsGapL 97.
Proof. exact (ctl_sound 93 lin3exe_line97.r97 ltac:(apply Nat.leb_le;reflexivity) eq_refl (eq_trans (eq_sym (ctl_q _ _)) t97)). Qed.
Lemma t133 : ctlQ 129 lin3ex6u_line133.r133=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem out133 : ~lin3yb1_root.rootGap 133 /\ ~lin3yb1_line.rowsGapL 133.
Proof. exact (ctl_sound 129 lin3ex6u_line133.r133 ltac:(apply Nat.leb_le;reflexivity) eq_refl (eq_trans (eq_sym (ctl_q _ _)) t133)). Qed.
