From L3 Require Import d31_to_e16_pi e12_to_e40_clsx e17_to_f74_low e184_to_e227_upper e222_to_e364_carry e26_to_e485_digits e27_to_e28_merge
 e30_to_e40_chk e38_to_e579_speed e83_to_e89_tokj e89_to_e701_range m1_to_m2_reent.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e94_reg.
Import lin3e35_kap lin3e20_zone lin3e89_tokj lin3e83_law lin3e94_reg lin3e92_inv lin3e38_l1c lin3e35_hcr lin3e38_sz lin3e223_place lin3e38_k2
 lin3e224_balance.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e18_geo lin3e27_geo lin3e224_bounds lin3e134_tok.
Import lin3e18_geo lin3e27_geo lin3e38_fin lin3e12_unit2 lin3e224_class lin3e224_bounds lin3e224_margin lin3e224_guard lin3e492_prices lin3e134_tok.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem early_tiny ka i t :
 (6<=ka)%nat -> expOK i (2+t) -> (i+20<=12*ka)%nat ->
 let v:=vv (crK ka) (remT ka i (2+t)) in
 1<=v /\ 100000000000000000000*v<=4^Z.of_nat (PK ka).
Proof.
 intros H E M v. assert (K:(3<=ka)%nat) by lia.
 pose proof (Yq_pos ka K i (2+t) ltac:(lia) E) as Z0.
 pose proof (Bq_pos ka) as B.
 split.
 - unfold v. rewrite (vv_tok ka K i (2+t) ltac:(lia) E).
   pose proof (Z.mul_pos_pos (17*Yq ka i (2+t)) (5*Bq ka-1) ltac:(lia) ltac:(lia)). lia.
 - assert (F:expOK (i+20) (2+t)) by (unfold expOK in *;lia).
   pose proof (proj1 (linear_price ka (i+20) (2+t) H ltac:(lia) M F)) as C.
   destruct (remT_range ka K (i+20) (2+t) ltac:(lia) F C) as (_ & T & _).
   pose proof (regP ka K) as R. rewrite (AP_R _ R) in T.
   pose proof (L_A _ R) as L.
   pose proof (far_index ka i (2+t) 10 K ltac:(lia) E) as D.
   change (256^Z.of_nat 10) with 1208925819614629174706176 in D.
   change (2*10)%nat with 20%nat in D. fold v in D.
   pose proof (far_index ka i (2+t) 9 K ltac:(lia) E) as D9.
   change (2*9)%nat with 18%nat in D9. fold v in D9.
   pose proof (remT_f ka K (i+18) (2+t) ltac:(lia) ltac:(unfold expOK in *;lia)) as G.
   replace (i+18+2)%nat with (i+20)%nat in G by lia.
   pose proof (proj1 (linear_price ka i (2+t) H ltac:(lia) ltac:(lia) E)) as A. destruct (remT_range ka K i (2+t) ltac:(lia) E A) as (J & _).
   pose proof (hcr0_K ka K) as C0.
   assert (J9:0<=remT ka (i+18) (2+t)).
   { change (256^Z.of_nat 9) with 4722366482869645213696 in D9.
     unfold v,vv in D9. clear - D9 J C0. lia. }
   unfold vv in D. clear - G J9 T L D. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Definition highBand ka r :=
 lo2K ka<=r /\ 0<=D02K ka+4*r<=4^Z.of_nat (upperP ka) /\ 0<=vL lam2 (kap2K ka) r.
Theorem early_band ka i t :
 (6<=ka)%nat -> expOK i (2+t) -> (i+20<=12*ka)%nat ->
 highBand ka (balanced ka (remT ka i (2+t))).
Proof.
 intros H E M. assert (K:(3<=ka)%nat) by lia.
 destruct (early_tiny ka i t H E M) as (V & Y).
 pose proof (proj1 (linear_price ka i (2+t) H ltac:(lia) ltac:(lia) E)) as A.
 destruct (remT_range ka K i (2+t) ltac:(lia) ltac:(unfold valOKh,expOK in *;lia) A) as (X & _).
 pose proof (hcr0_K ka K) as C.
 pose proof (regP ka K) as R. pose proof (lin3e38_sz.A_big _ R) as L.
 pose proof (n_A _ R) as D.
 pose proof (slope_bound _ L) as S0'. rewrite <- (FF_A ka K) in S0'.
 fold (upperSlope ka) in S0'.
 pose proof (balance_bound _ (Z.of_nat (PK ka)) (remT ka i (2+t)) (crK ka) (upperSlope ka) L ltac:(lia) ltac:(lia)
    ltac:(lia) C V Y S0') as B.
 assert (P:0<=vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))).
 { rewrite factor_balance. apply Z.mul_nonneg_nonneg;[|lia].
   unfold magnify. assert (0<=upperSlope ka) by (clear - L S0';nia). lia. }
 split;[|split;[|exact P]];clear P;
 unfold balanced,upperBalance,upperBase;rewrite step_delta,(compact_con ka K);
 unfold lo2K,D02K,RloN2;try rewrite raised_power;unfold Pnx;clear - B;lia.
Qed.
