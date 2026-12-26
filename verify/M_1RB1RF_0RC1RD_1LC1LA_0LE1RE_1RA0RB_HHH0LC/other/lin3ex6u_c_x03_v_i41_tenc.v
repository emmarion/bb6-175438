From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e302_pure lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e532_budget lin3e570_ready lin3ex6_open lin3ex6u_c_x03_v_i34_line lin3ex6u_c_x03_v_i35_chain lin3ex6u_c_x03_v_i35_ten lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower lin3i34_ten lin3i35_chain lin3x17_row lin3x21_open.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e226_space lin3h30_ladder lin3e39_inst lin3e20_zone lin3e223_place lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_grow lin3i27_rect lin3i31_tower lin3i34_ten lin3i35_chain.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K ka kc jc kk).
Local Notation C := (Pnx (lin3e223_place.upperP ka)).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation W5 := (factor (dP (e4 (level n) 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 (level n) (coefAt 4 1))).
Local Notation WG := (WT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) W5).
Theorem rects_ten j : (9<=ka<=ka)%nat -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka ->
 forall i, (i<=ka-6)%nat -> rowRect (dscG ka (S i)) (WG i)
   (childClock (lowD d2 (dscG ka) (S i)) (lowR n d2 (dscG ka) (S i))) (UfN (ka-6) i) (KfN (ka-6) i).
Proof.
 intros K J Cert Lf. pose proof (t_big ka ltac:(lia)) as T.
 pose proof (lin3ex6u_c_x03_v_i35_ten.three_exact ka j K J Cert Lf) as R3.
 set (M:=(ka-6)%nat) in *.
 assert (PM:(2*M<=4^M)%nat) by (clear;generalize M;intro m;induction m as [|m IH];[cbn;lia|rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 4 m ltac:(lia));lia]).
 assert (RL1:RL ka (4*(211*4^M)+24)) by (apply (lin3ex6u_c_x03_v_i34_line.root_wide ka _ K);fold M;lia).
 assert (RL2:RL ka (4*(211*4^M+9)+24)) by (apply (lin3ex6u_c_x03_v_i34_line.root_wide ka _ K);fold M;lia).
 pose proof (lin3ex6u_c_x03_v_i35_chain.tower_exact ka 0 M (3*4^M) (211*4^M) x3 K ltac:(unfold M;lia)
   ltac:(rewrite !Nat.pow_succ_r';lia) ltac:(rewrite !Nat.pow_succ_r';lia) RL1 RL2 R3) as TR.
 cbv zeta in TR.
 intros i Hi. destruct (TR i Hi) as (R & _). rewrite (clock_eq n kc jc kk i) in R. exact R.
Qed.
End Rows.
