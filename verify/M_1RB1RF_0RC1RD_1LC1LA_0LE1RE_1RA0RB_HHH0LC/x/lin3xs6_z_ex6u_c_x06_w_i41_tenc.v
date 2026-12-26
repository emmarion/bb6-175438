(* lin3xs6_z_ex6u_c_x06_w_i41_tenc: lin3ex6u_c_x06_w_i41_tenc WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex6u_c_x06_w_i41_tenc. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e249_guard lin3e302_pure lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e532_budget lin3e570_ready lin3e714_reserve lin3xs6_z_e714_reserve lin3e83_law lin3e92_crossz lin3e93_sweep lin3ex6_open lin3ex6u_c_x03_v_i35_ten lin3ex6u_c_x06_w_i31_tower lin3ex6u_c_x06_w_i34_ten lin3ex6u_c_x06_w_i41_tenf lin3xs6_z_ex6u_c_x06_w_i41_tenf lin3f07_parent lin3f83_class lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3i25_band lin3i25_sizes lin3i27_grow lin3i27_rect lin3i31_tower lin3i34_ten lin3i41_tenc lin3i41_tenf lin3r_rules lin3x03_pay lin3x17_row lin3x21_open.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f07_parent lin3e221_loop lin3e532_budget lin3e93_sweep lin3e92_crossz lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e226_space lin3h30_ladder lin3e39_inst lin3e20_zone lin3e223_place lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e41_fin.
From L3 Require Import lin3e302_pure lin3h32_line.
From L3 Require Import lin3h32_rows lin3h36_four.
From L3 Require Import lin3i27_grow lin3i27_rect lin3i31_tower lin3i34_ten lin3i25_sizes lin3i25_band.
From L3 Require Import lin3i41_tenc.
From L3 Require Import lin3ex6u_c_x06_w_i41_tenc.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation matureLine := lin3x03_pay.anyLevel.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation rects_ten := (lin3i41_tenc.rects_ten n kc jc kk).
Local Notation ka := (level n).
Local Notation d2 := (d3K ka kc jc kk).
Local Notation C := (Pnx (lin3e223_place.upperP ka)).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation W5 := (factor (dP (e4 (level n) 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 (level n) (coefAt 4 1))).
Local Notation WG := (WT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) W5).
Theorem ten_closedF j FbN res fc m0 y (mid:Q*tape) v r0 X kd hd bb st :
 let M:=(ka-6)%nat in let f:=farX (exitSize n) C (ka-4) in let e1:=(2+v+f)%nat in
 (9<=ka<=ka)%nat -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka -> (m0<=ka-6)%nat ->
 creditAt res (exitSize n) fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> lin3e249_guard.scales5 f v ->
 lin3xs6_z_e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 gapOK n fc m0 y ->
 (2*rowP C (S (S M))+9<=e1)%nat -> (e1+5<=rowP C (S (S (S M))))%nat ->
 irrGrown n d2 (dscG ka) FbN (lin3f07_parent.endTail st) m0 y mid ->
 exists dst, mid -[tm]->+ dst /\ lin3i41_tenf.irrTenF n d2 (dscG ka) FbN M kd e1 dst.
Proof.
 intros M f e1 K J Cert Lf Hm Cr Band Top K5 Mg Kn GO He1 He2 G.
 pose proof (t_big ka ltac:(lia)) as T.
 apply (lin3xs6_z_ex6u_c_x06_w_i41_tenf.irr_grown_tenF n d2 (W2 ka) (208*4^(ka-6)+48) (104*4^(ka-6)+24) (dscG ka) FbN res fc m0 y mid v r0 X kd hd bb st
   (WG (ka-6)%nat) 9 4 Hm).
 - intros i Hi. split;[|exact (lin3ex6u_c_x06_w_i31_tower.tower_ok n kc jc kk j i K J Cert Lf ltac:(lia))].
   apply (lin3ex6u_c_x06_w_i34_ten.line_ten n j kc jc kk _ _ K J Cert).
   pose proof (Nat.pow_le_mono_r 4 i (ka-6) ltac:(lia) ltac:(lia)) as Pi. lia.
 - apply (lin3ex6u_c_x06_w_i34_ten.line_ten n j kc jc kk _ _ K J Cert). lia.
 - exact (lin3ex6u_c_x06_w_i31_tower.tower_ok n kc jc kk j _ K J Cert Lf (le_n _)).
 - exact (lin3ex6u_c_x03_v_i35_ten.tower_ten n kc jc kk j K J Cert Lf).
 - pose proof (lin3e92_crossz.pK_big ka ltac:(lia)) as B. unfold lin3e83_law.pK in B. lia.
 - exact Cr.
 - exact Band.
 - exact Top.
 - exact K5.
 - exact Mg.
 - exact Kn.
 - exact GO.
 - exact (regA_row ka _ ltac:(lia)).
 - exact He1.
 - exact He2.
 - exact G.
Qed.
End Rows.
