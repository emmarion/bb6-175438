
From BusyCoq Require BB62 TM.
From L3 Require lin3e20_zone lin3e223_place lin3e257_budget lin3e257_measured lin3e41_tow lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_pass lin3ex4_root lin3f27_link lin3i22_rear lin3i42_link lin3i48_level lin3r_rules lin3v05_end lin3w11_rows lin3w12_rowg lin3w23_marker lin3w41_band lin3w43_face lin3w48_c_w12_level lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w43_level lin3w48_fast lin3w54_wfast lin3x05_case lin3x05_cross lin3x05_guard lin3x05_pass lin3x05_shape lin3x05_site lin3xd7_root lin3xd9_reg lin3xe0_reg lin3xe2_num lin3xe2_reg lin3xe2_rows lin3xe6_odd lin3xf5_kid lin3xg0_reg lin3xg0_rest lin3xh1_reg lin3xh1_root lin3xi2_face lin3xi2_num lin3xi9_reg lin3xm8_reg lin3xo5_root lin3xp0_reg lin3xp1_reg lin3xp1_stop lin3xp7_gone lin3xs4_more lin3xs4_parts lin3xs4_product lin3xs4_roots lin3xs4_rows lin3xs4_stop lin3xs4_tails lin3y03_gap lin3y04_switch.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
From L3 Require Import lin3xe2_num.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
Lemma mod_nat k C a : Z.of_nat (rootDate k)=C -> (C mod 4=?Z.of_nat a)%Z=true -> rootDate k mod 4=a.
Proof. intros V H. apply Z.eqb_eq in H. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. exact H. Qed.

From L3 Require lin3e38_lvl lin3w48_c_w12_level lin3xu0_cap lin3xs4_reg lin3xu0_row lin3xu0_state lin3xu0_level lin3xu0_arr lin3xu0_arrive lin3exv_dates lin3exv_edge lin3xt3_two.
From L3 Require lin3xe2_reg lin3xe2_num.
From L3 Require Import lin3xs4_reg lin3xu0_state lin3xu0_kind.
Local Notation rkind := lin3xe2_num.rkind.
Local Notation arrT := lin3xu0_arr.arrT.
Local Notation okPaid := lin3xu0_arr.okPaid.
Local Notation quiet := lin3xu0_arrive.quiet.
Local Notation FE := lin3f27_link.FE.
Local Notation isF1 := lin3w48_c_w12_level.isF1.
From L3 Require lin3xu8_arr.
From L3 Require Import lin3xu0_reg.
Local Open Scope nat_scope.
Local Notation arrT8 := lin3xu8_arr.arrT8.

From L3 Require lin3ya0_width lin3ya0_z_w48_fast lin3xu8_arr lin3xu8_entry lin3xu8_pass lin3xv4_state lin3xv4_prod lin3xv4_two lin3xt2_prod lin3xs4_stop lin3xs4_roots lin3xu0_level lin3xt2_reg.
From L3 Require Import lin3xu0_reg.
Local Open Scope nat_scope.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation Lean := lin3xv4_state.Lean.
Local Notation regs := lin3xv4_state.regs.
Local Notation leanNext := lin3xv4_state.leanNext.
(* lin3xv4_reg (stage lin3xv4): THE THIN BRANCH of a regular level (pinch or fold) whose ROW TWO LEANS (price between 8 and 10.66 tops; from 8.67 at an even date), under a plain root.
   The table is lin3xs4_reg.ProdLevel, unchanged; of its first row only the date is read.  Stop, root and the rows from three up are the installed tests (rowsK, newT: row three any state but Carry, or Carry under a paid row four; four and up quiet or spent).
   leanLevelT, lean_step; leanOver old, lean_over (sound), lean_keep (what old accepts stays accepted). *)
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation tabW k X n := (lin3ya0_z_w48_fast.getE k X (lin3ya0_z_w48_fast.table k X n)).
Definition leanRows (k z:nat) (X F:Z) (rows:list (Z*lin3xe2_num.rkind)) : bool :=
 let us:=lin3xe2_reg.fill (3+z) (F+1)%Z rows in let tb:=getE k X (table k X (3+z)) in let tw:=tabW k X (3+z) in match us with
 | nil => false
 | (U2,_)::us3 => let vs:=statesK ((U2-9)/4)%Z us3 in lin3xv4_state.leanT k (tw 0) U2 (F+1)%Z X &&& lin3xv4_state.rowsKW k X tb tw 1 false ((U2-9)/4)%Z us3 &&&
    lin3xu8_arr.newT ((U2,Paid)::vs) &&& lin3w48_c_w12_level.isF1 (List.last (rowsFr (leanNext U2) vs) (leanNext U2)) end.
Definition leanLevelT (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let C:=pC t in numG k z t &&&
 (if oneStop n0 (pS t) (pQ t) then true else twoStop n0 (pS t) (pQ t)) &&& plainR (pR t) &&& rootT k (pR t) C &&& leanRows k z X ((C-12)/4)%Z (rowsAll t).
Lemma regs_len us : length (regs us)=length us. Proof. apply List.length_map. Qed.
Lemma last_two {A} (l:list A) : forall x f g,List.last (x::l) f=List.last (x::l) g.
Proof. induction l as [|a l IH];intros x f g;[reflexivity|]. exact (IH a f g). Qed.
Lemma last_down {A} (l:list A) g f : List.last (g::l) f=List.last l g.
Proof. destruct l as [|a l];[reflexivity|]. exact (last_two l a f g). Qed.
Lemma regs_last us : forall f,lin3xv4_state.elast f (regs us)=List.last (rowsFr f us) f.
Proof.
 induction us as [|[U st] us IH];intro f;[reflexivity|]. cbn [lin3xv4_state.regs List.map fst snd lin3xv4_state.elast lin3xv4_state.enextS rowsFr]. fold (regs us). rewrite IH.
 cbv zeta. symmetry. apply last_down.
Qed.
Lemma regs_low us : lin3xu8_arr.newT us=true -> List.forallb (fun p=>negb (lin3xv4_state.eCarry (snd p))) (List.skipn 2 (regs us))=true.
Proof.
 intro H. pose proof (lin3xu8_arr.new_low us H) as L. unfold lin3xu0_level.lowCarry in L. revert L. unfold lin3xv4_state.regs. rewrite List.skipn_map.
 generalize (List.skipn 2 us). intro l. induction l as [|p l IH];[reflexivity|]. cbn [List.map List.forallb snd lin3xv4_state.eCarry]. intro L. apply andb_prop in L. destruct L as (L0 & L). rewrite L0. exact (IH L).
Qed.
Lemma rows_split k X tb tw us : forall U2 M,lin3xv4_state.erowsS k X tb tw 0 false M ((U2,Lean)::us)=lin3xv4_state.leanT k (tw 0) U2 M X &&& lin3xv4_state.erowsS k X tb tw 1 false ((U2-9)/4)%Z us.
Proof. reflexivity. Qed.
Theorem lean_step n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> leanLevelT n0 z t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold leanLevelT,numG in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & Pl). apply both in H. destruct H as (H & St).
 do 5 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in H. rename H into Kz. apply Nat.leb_le in A3. apply Z.leb_le in A,A0,A1,A2. rename A3 into Z2. assert (Z1:1<=z) by (clear - Z2;lia).
 assert (K:7<=k) by (clear - Kz;lia).
 destruct (root_ok k _ _ K Ro) as (V & P64 & _). assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A1;lia).
 pose proof (final_ok k (pC t) ltac:(clear - A1;lia) V) as EF. pose proof (cap_ok z A2) as Zb.
 assert (Sp:exists mm,StopOK (S n0) z mm /\ lin3xs4_parts.Vis n0 mm).
 { destruct (oneStop n0 (pS t) (pQ t)) eqn:O.
   - destruct (one_stop n0 z Kz Z1 P64 _ _ O) as (VQ & Sk). exists (S (lastTurn k)). split;[apply Sk;[fold k in VQ;fold k;clear - V VQ A0;lia|exact Big]|left;reflexivity].
   - destruct (two_stop n0 z Kz Z1 P64 _ _ St) as (VQ & Sk). destruct (Sk ltac:(fold k in VQ;fold k;clear - V VQ A0;lia)) as (Sk1 & Pos).
     exists (S (S (lastTurn k))). split;[exact Sk1|right;exact (conj eq_refl Pos)]. }
 destruct Sp as (mm & Sk & Vi). destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & _ & Lb & Rk).
 set (F:=((pC t-12)/4)%Z) in *. unfold leanRows in Rw. cbv zeta in Rw. destruct (lin3xe2_reg.fill (3+z) (F+1)%Z (rowsAll t)) as [|[U2 kd] us3] eqn:Ef;[discriminate Rw|].
 pose proof (lin3xe2_reg.fill_len (3+z) (F+1)%Z (rowsAll t)) as Lf. rewrite Ef in Lf. cbn [length] in Lf.
 apply both in Rw. destruct Rw as (Rw & Fr). apply both in Rw. destruct Rw as (Rw & Ar). apply both in Rw. destruct Rw as (Le & Rk3).
 destruct (lin3xv4_state.rowsKW_states _ _ _ _ _ _ _ _ Rk3) as (vs & Rs & Es). rewrite <-Es in Ar,Fr. change ((U2,Paid)::flats vs) with (flats ((U2,Paid)::vs)) in Ar. rewrite lin3xu8_arr.new_flats in Ar. rewrite flats_front in Fr.
 assert (Ln:length vs=2+z) by (rewrite <-flats_len,Es,states_len;lia).
 assert (EM:Z.of_nat (lin3xu0_row.rM k 0)=(F+1)%Z) by (change (lin3xu0_row.rM k 0) with (S (finalK k));lia).
 pose proof (scale_ok k) as EX.
 assert (Es0:lin3xv4_state.erowsS k (scaleT k) (getE k (scaleT k) (table k (scaleT k) (3+z))) (tabW k (scaleT k) (3+z)) 0 false (F+1)%Z ((U2,Lean)::regs vs)=true) by (rewrite rows_split,Le,Rs;reflexivity).
 destruct (lin3xv4_state.erows_sound k (scaleT k) _ _ K A EX (fun j=>get_eq k (scaleT k) (3+z) j) (fun j=>lin3ya0_z_w48_fast.get_eq k (scaleT k) (3+z) j) ((U2,Lean)::regs vs) 0 false (F+1)%Z FE ltac:(cbn [length];rewrite regs_len;lia) EM ltac:(discriminate) ltac:(discriminate) Es0) as ((LeF & _ & _ & Fe) & _). pose proof (lin3xv4_state.regs_facts k vs 1 Fe) as Fs.
 assert (Ps:lin3xu8_entry.Pass n0 z (rowsV k 1 false vs)).
 { clear - Ar Ln Fs Kz Z1. destruct vs as [|[U3 s3] vs];[discriminate Ar|]. cbn [lin3xu8_arr.newT] in Ar. cbn [length] in Ln.
   assert (Ds:s3=Carry \/ s3<>Carry) by (destruct s3;[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity]).
   destruct Ds as [->|N3].
   - destruct vs as [|[U4 s4] vs];[discriminate Ar|]. apply both in Ar. destruct Ar as (O4 & Nc). cbn [length] in Ln. exact (lin3xu8_entry.pass_carry n0 z Kz vs U3 U4 s4 ltac:(lia) Nc O4 Fs).
   - refine (lin3xu8_entry.pass_plain n0 z Kz Z1 vs U3 s3 ltac:(lia) _ N3 Fs). destruct s3;try exact Ar. exfalso;exact (N3 eq_refl). }
 apply (lin3xv4_prod.product_levelL n0 z mm (lin3xt2_prod.ofOld n0 R) (lin3xv4_state.erowsB k 0 false ((U2,Lean)::regs vs)) Kz Sk).
 - exact (lin3xv4_prod.old_walk n0 z mm R Kz Sk (Rk mm Vi)).
 - refine (lin3xv4_two.entry_lean n0 z Kz Z1 Zb R (rowsV k 1 false vs) _ LeF Ps Lb _). intro Y. cbn [lin3xv4_state.erowsB lin3xv4_state.eCarry]. rewrite lin3xv4_state.regs_runs. reflexivity.
 - refine (lin3xv4_prod.estate_rows n0 z (scaleT k) (F+1)%Z _ _ false ((U2,Lean)::regs vs) _ Kz Z2 A EX (fun j=>get_eq k (scaleT k) (3+z) j) (fun j=>lin3ya0_z_w48_fast.get_eq k (scaleT k) (3+z) j) EM ltac:(discriminate) ltac:(discriminate) ltac:(cbn [length];rewrite regs_len;lia) _ Es0 _).
   + exact (regs_low ((U2,Paid)::vs) Ar).
   + cbn [lin3xv4_state.elast lin3xv4_state.enextS]. rewrite regs_last. destruct (List.last _ _);try discriminate Fr;reflexivity.
 - exact Start.
 - exact Nx.
Qed.
Definition leanOver (old:nat->nat->ProdLevel->bool) (n0 z:nat) (t:ProdLevel) : bool := if leanLevelT n0 z t then true else old n0 z t.
Theorem lean_over old : lin3xt2_reg.stepS old -> lin3xt2_reg.stepS (leanOver old).
Proof. intros Old n0 z t src Start Nx H. unfold leanOver in H. destruct (leanLevelT n0 z t) eqn:E;[exact (lean_step n0 z t src Start Nx E)|exact (Old n0 z t src Start Nx H)]. Qed.
Theorem lean_keep old n0 z t : old n0 z t=true -> leanOver old n0 z t=true.
Proof. intro H. unfold leanOver. rewrite H. destruct (leanLevelT n0 z t);reflexivity. Qed.
End WidthS.
