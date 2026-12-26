From L3 Require lin3e221_loop lin3e27_geo lin3e302_pure lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e570_ready lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower lin3x17_row lin3x34_c_i40_rows.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e302_pure lin3e27_geo lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Lemma base_mass d W (x:nat->Z) U K : rowRect d W x U K -> vL (dlam d) (dkap d) (x 0%nat)=W.
Proof.
 intros (_ & _ & _ & _ & _ & Hin & _). pose proof (Hin 0%nat (Nat.le_0_l _)) as M.
 unfold lin3h32_line.massG in M. rewrite M. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l.
Qed.
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Opaque lin3h22_values.amountAt.
Lemma rect_lowW n a b c (Uf Kf:nat->nat) i :
 lin3x34_c_i40_rows.priceInv (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   (W5 (level n)) (childClock (e4 (level n) 0) (childClock (d3K (level n) 17 17 0) (am (level n) 0) 0%nat)) Uf Kf (fun _=>1) i ->
 rowRect (dscG (level n) (S i))
  (WT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 (level n)) i)
  (childClock (lin3i27_grow.lowD (d3K (level n) a b c) (dscG (level n)) (S i)) (lin3i27_grow.lowR n (d3K (level n) a b c) (dscG (level n)) (S i)))
  (Uf i) (Kf i).
Proof. intros (R & _). rewrite (clock_eq n a b c i) in R. exact R. Qed.
