From L3 Require lin3e15_ucls lin3e41_tow lin3h32_line lin3i27_rect lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e15_ucls lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3i27_rect.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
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
