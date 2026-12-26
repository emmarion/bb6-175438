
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
From L3 Require lin3xw7_ready.
From L3 Require lin3xv4_l971 lin3xw4_row lin3xv6_kind lin3h78_wide lin3w11_rows lin3e38_sz.
(* lin3xw4b_gap (stage lin3xw4b): THE GAP IS NOT EMPTY-SHAPED: lin3xw4_row.GAP_rest is FALSE at a real level.
   rest_false : any level accepted by lin3xv4_reg's lean branch has no row in GAP_rest (row two leans, every other row has a kind of lin3xu0_state).
   rest_971   : ~ GAP_rest 971, from the proved check lin3xv4_l971.checked (no new computation). *)
Local Notation Fact := lin3xu0_state.Fact.
Local Notation Facts := lin3xu0_state.Facts.
Lemma facts_nth k us : forall j0 i,Facts k j0 us -> i<length us -> exists st,Fact k (j0+i) st.
Proof.
 induction us as [|[U st] us IH];intros j0 i F L;[cbn in L;lia|]. destruct F as (A & _ & _ & F). destruct i as [|i].
 - exists st. rewrite Nat.add_0_r. exact A.
 - destruct (IH (S j0) i F ltac:(cbn in L;lia)) as (s & Hs). exists s. replace (j0+S i) with (S j0+i) by lia. exact Hs.
Qed.
Lemma fact_not_miss k j st : 7<=k -> j+4<=k -> Fact k j st -> ~lin3xv6_kind.row_miss k j.
Proof.
 intros K J F (Jm & Ap & Tl). pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs. pose proof (lin3h78_wide.ap_form _ Rs) as A0. pose proof (lin3w11_rows.size_pow _ (proj1 Rs)) as Sp.
 unfold lin3xv6_kind.price,lin3xv6_kind.rowToll in *. destruct st;cbn [lin3xu0_state.Fact] in F.
 - lia.
 - lia.
 - lia.
 - destruct F as (_ & (_ & _ & Lo & _)). lia.
 - destruct F as (_ & _ & C). unfold lin3e772_index.chargeAt in C. lia.
 - destruct F as (_ & _ & _ & C). unfold lin3e772_index.chargeAt in C. lia.
Qed.
Lemma lean_not_rest k : 7<=k -> lin3xv4_state.LeanF k 0 -> ~lin3xw4_row.miss_rest k 0.
Proof.
 intros K (Jm & Bg & Lo & Hi & Ev & Last) M. pose proof (lin3xu0_row.row_reg k 0 K ltac:(lia)) as RA. pose proof (proj1 RA) as Rs. pose proof (lin3w11_rows.size_pow _ (proj1 Rs)) as Sp.
 assert (B:2*(16*k+80)<=lin3xu0_row.rU k 0).
 { destruct (Nat.le_exists_sub 7 k K) as (z & E & _). apply (lin3xw7_ready.bound_auto k z 0 E ltac:(lia)).
   replace (k-5-0) with (2+z) by lia. rewrite Nat.pow_add_r. change (4^2) with 16. pose proof (Nat.pow_gt_lin_r 4 z ltac:(lia)). lia. }
 unfold lin3xw4_row.miss_rest,lin3xv6_kind.price in M. lia.
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation tabW k X n := (lin3ya0_z_w48_fast.getE k X (lin3ya0_z_w48_fast.table k X n)).
Theorem rest_false n0 z t : lin3xv4_reg.leanLevelT n0 z t=true -> ~lin3xw4_row.GAP_rest (level (S n0)).
Proof.
 intros H. unfold lin3xv4_reg.leanLevelT,numG in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & Pl). apply both in H. destruct H as (H & St).
 do 5 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in H. rename H into Kz. apply Nat.leb_le in A3. apply Z.leb_le in A,A0,A1,A2. rename A3 into Z2.
 assert (K:7<=k) by (clear - Kz;lia).
 set (F:=((pC t-12)/4)%Z) in *. unfold lin3xv4_reg.leanRows in Rw. cbv zeta in Rw. destruct (lin3xe2_reg.fill (3+z) (F+1)%Z (rowsAll t)) as [|[U2 kd] us3] eqn:Ef;[discriminate Rw|].
 pose proof (lin3xe2_reg.fill_len (3+z) (F+1)%Z (rowsAll t)) as Lf. rewrite Ef in Lf. cbn [length] in Lf.
 apply both in Rw. destruct Rw as (Rw & Fr). apply both in Rw. destruct Rw as (Rw & Ar). apply both in Rw. destruct Rw as (Le & Rk3).
 destruct (lin3xv4_state.rowsKW_states _ _ _ _ _ _ _ _ Rk3) as (vs & Rs & Es).
 assert (Ln:length vs=2+z) by (rewrite <-flats_len,Es,states_len;lia).
 assert (EM:Z.of_nat (lin3xu0_row.rM k 0)=(F+1)%Z) by (change (lin3xu0_row.rM k 0) with (S (lin3e668_law.finalCall (lin3e671_law.rootDate k)));destruct (root_ok k _ _ K Ro) as (V & _);pose proof (final_ok k (pC t) ltac:(clear - A1;lia) V);lia).
 pose proof (scale_ok k) as EX.
 assert (Es0:lin3xv4_state.erowsS k (scaleT k) (getE k (scaleT k) (table k (scaleT k) (3+z))) (tabW k (scaleT k) (3+z)) 0 false (F+1)%Z ((U2,lin3xv4_state.Lean)::lin3xv4_state.regs vs)=true) by (rewrite lin3xv4_reg.rows_split,Le,Rs;reflexivity).
 destruct (lin3xv4_state.erows_sound k (scaleT k) _ _ K A EX (fun j=>get_eq k (scaleT k) (3+z) j) (fun j=>lin3ya0_z_w48_fast.get_eq k (scaleT k) (3+z) j) ((U2,lin3xv4_state.Lean)::lin3xv4_state.regs vs) 0 false (F+1)%Z FE ltac:(cbn [length];rewrite lin3xv4_reg.regs_len;lia) EM ltac:(discriminate) ltac:(discriminate) Es0) as ((LeF & _ & _ & Fe) & _).
 pose proof (lin3xv4_state.regs_facts k vs 1 Fe) as Fs.
 intros (j & J & Mi & Mr). destruct j as [|j].
 - exact (lean_not_rest k K LeF Mr).
 - destruct (facts_nth k vs 1 j Fs ltac:(lia)) as (st & Fj). exact (fact_not_miss k (S j) st K ltac:(lia) Fj Mi).
Qed.
End WidthS.
Theorem rest_971 : ~lin3xw4_row.GAP_rest 971.
Proof. exact (@rest_false (lin3ya0_width.W 2006) 966 964 lin3xv4_l971.table lin3xv4_l971.checked). Qed.
