From L3 Require lin3e15_ucls lin3e267_class lin3e270_range lin3e27_geo lin3e288_reserve lin3e304_many lin3e38_k2 lin3e38_lvl lin3e41_fin lin3e41_tow lin3e525_tick lin3e549_gate lin3e555_order lin3e570_ready lin3e570_row lin3e581_range lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h68_price lin3h70_third lin3i27_rect lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e38_lvl lin3e15_ucls lin3h32_line.
Local Open Scope Z_scope.
Local Opaque kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_rect.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation BL ka := (lin3h68_price.basePriceL true ka).
Local Notation TBL ka := (lin3h70_third.thirdBaseL true ka).
Local Notation seedL ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation childH := lin3e581_range.childH.
Local Notation rowList := lin3e570_row.rowList.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation PL := lin3e38_lvl.PL.
Section ChainP.
Variables (ka i0:nat) (cl:lin3e15_ucls.ucl) (h0 kc0 jc0 kk0:nat) (fa fb fw:nat->nat).
Variables (W0:Z) (x0:nat->Z) (Uf Kf:nat->nat) (Bf:nat->Z).
Local Notation rowX := (rowT ka i0 cl h0 kc0 jc0 kk0 fa fb fw).
Local Notation WX := (WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0).
Local Notation XX := (XT ka i0 cl h0 kc0 jc0 kk0 fa fb fw x0).
Definition priceInv (j:nat) : Prop :=
 rowRect (rowX j) (WX j) (XX j) (Uf j) (Kf j) /\
 Bf j*(cfL (dlam (rowX j)) (Uf j) (Kf j)*WX j)<=2*dlam (rowX j)*4^Z.of_nat (dP (rowX j)).
End ChainP.
