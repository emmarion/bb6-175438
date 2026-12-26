(* lin3ya0_z_xe4_miss: lin3xe4_miss, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e668_law lin3e670_initial lin3e699_pin lin3e787_stop lin3f01_guard lin3i45_band lin3v04_band lin3v08_fold lin3xs6_z_v08_fold lin3v15_empty lin3xs6_z_v15_empty lin3w02_s16gen lin3w13_rootg lin3w14_rootg lin3w15_turn lin3w17_turn lin3w22_mid lin3w23_turn32 lin3w24_rootg lin3w24_turn35 lin3w26_turn44 lin3w27_under lin3w32_low lin3w32_turn68 lin3w41_band lin3w43_contact lin3w48_c_w43_level lin3ya0_z_w48_c_w43_level lin3x05_case lin3x05_guard lin3xs6_z_x05_guard lin3xe4_price lin3xe4_stop lin3xs6_z_xe4_stop lin3w24_rootg.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e309_factors lin3e546_gate lin3e547_product lin3e555_order lin3e671_law lin3e697_power lin3e696_last lin3e695_law lin3e259_index lin3e92_crossz.
From L3 Require Import lin3i04_start lin3e699_guard lin3e547_product lin3i20_start lin3i23_num lin3e695_law.
From L3 Require Import lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xe4_miss.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate Z.pow.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn pK P0K Yq.
Local Notation measured := lin3e699_pin.measured.
Definition fineP (k:nat) (C L a f:Z) : bool := leZ (pairU (C/2) ((a*L+1)*massY k)) (powD2 k (f*N2)).
Definition missT (k:nat) (C:Z) : bool :=
 (64<=?scaleT k) &&& (4<=?C) &&& limitP k C &&& aboveP k C (topL C) (lam2*2^30+1) 1 &&& Z.odd C &&& underP k C (midL C) 31999 &&&
 aboveP k C (topL C) (864*lam2*2^32) 100 &&& fineP k C (topL C) 10000 346239.
Lemma fine_ok k C L a f : (7<=k)%nat -> 64<=pK k -> 4<=C -> 0<=L -> 0<=a -> 0<=f<=1000000 -> fineP k C L a f=true ->
 (a*(paired^(C/2)*L)+f)*Yq k 20 5*N1<=f*(N2*lin3e309_factors.base_power k).
Proof.
 intros K P C4 L0 A0 F H. pose proof (half_nn C C4) as A. pose proof (mass_nn k K) as M.
 assert (B:1000000<=paired^(C/2)).
 { refine (Z.le_trans _ (paired^1) _ _ _);[rewrite Z.pow_1_r;vm_compute;discriminate|]. apply Z.pow_le_mono_r;[vm_compute;reflexivity|lia]. }
 assert (N0:0<=N2) by (vm_compute;discriminate). assert (AL:0<=a*L) by (apply Z.mul_nonneg_nonneg;assumption).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok (C/2) ((a*L+1)*massY k) ltac:(lia) ltac:(apply Z.mul_nonneg_nonneg;lia)) (powD2_ok k (f*N2) ltac:(apply Z.mul_nonneg_nonneg;lia)) H) as G.
 unfold lin3e309_factors.base_power. set (p:=paired^(C/2)) in *. clearbody p.
 replace (f*(N2*2^pK k)) with (f*N2*2^pK k) by ring. refine (Z.le_trans _ _ _ _ G).
 replace ((a*(p*L)+f)*Yq k 20 5*N1) with ((a*(p*L)+f)*massY k) by (unfold massY;ring).
 replace (p*((a*L+1)*massY k)) with ((a*(p*L)+p)*massY k) by ring. apply Z.mul_le_mono_nonneg_r;[exact M|clear - B F;lia].
Qed.
Theorem miss_ok k C : (7<=k)%nat -> missT k C=true ->
 Z.of_nat (rootDate k)=C /\ 64<=pK k /\ (rootDate k mod 2=1)%nat /\ lin3xe4_stop.early k /\ missBand k.
Proof.
 intros K H. unfold missT in H. do 7 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Z.leb_le in H,A5. rewrite <-(scale_ok k) in H. rename H into P, A5 into C4.
 pose proof (date_ok k C K P C4 A4 A3) as E.
 split;[rewrite E;exact (cn_val C C4)|]. split;[exact P|]. split;[rewrite E;exact (odd_nat C C4 A2)|].
 pose proof (top_gain C C4) as Tg. pose proof (mid_gain C C4) as Mg. pose proof (half_le C C4) as Hl.
 change (lin3e547_product.increase (Z.to_nat C)) with (lin3e555_order.gainAt lam2 (Z.to_nat C) (lin3e259_index.markerAt 2 (Z.to_nat C))) in Tg.
 assert (J:(lin3e259_index.markerAt 2 (Z.to_nat C)<=Z.to_nat C)%nat).
 { unfold lin3e259_index.markerAt. clear - C4. pose proof (Nat.Div0.mul_div_le (Z.to_nat C+1) 2). lia. }
 split.
 - unfold lin3xe4_stop.early. rewrite E.
   apply (lin3w27_under.under_ap_sharp k _ _ K P Hl). rewrite Mg. exact (under_ok k C K C4 _ 31999 (mid_nn C) ltac:(lia) A1).
 - unfold missBand,lin3x05_guard.contact. cbv zeta. rewrite E. split.
   + apply (lin3xe4_price.contact_ge k _ _ K P J). rewrite Tg.
     exact (above_ok k C K C4 (topL C) (864*lam2*2^32) 100 (top_nn C) ltac:(vm_compute;discriminate) ltac:(discriminate) A0).
   + apply (lin3xe4_price.contact_le k _ _ K P J). rewrite Tg.
     exact (fine_ok k C _ 10000 346239 K P C4 (top_nn C) ltac:(discriminate) ltac:(lia) A).
Qed.
End WidthS.
