(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62.
From L3 Require Import d0_to_e18_cycle e137_to_e293_walk e206_to_e618_low e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e242_to_f44_endv
 e270_to_e615_leaf e318_to_i23_rows e445_to_i49_final e494_to_h10_route e495_to_e498_short e516_to_e581_gate e556_to_i44_tape e83_to_e105_model.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h92_meter.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e137_cnt lin3e223_cycle lin3e308_gate lin3e308_test lin3e368_origin lin3e653_find.
Local Open Scope Z_scope.
Local Opaque pK P0K cntA.
Definition measuredL k q := Yq k 17 4*lam2^Z.of_nat (q+2).
Definition chargeL k q := 160*1021*256*1021*measuredL k q.
Definition turnsOKL k q := chargeL k q <? 2^pK k.
Lemma meter_formulaL k q :
 lin3e308_gate.amount k (17+8*q) (2+2*q)=Yq k 17 4*lam2^Z.of_nat q.
Proof.
 unfold lin3e308_gate.amount,Yq. rewrite !p2_pow.
 replace (Z.of_nat (2+(2+2*q)-2)) with (2+2*Z.of_nat q) by lia.
 replace (4*Z.of_nat (17+8*q)-6-8*(2+2*Z.of_nat q)) with (46+16*Z.of_nat q) by lia.
 change (4*Z.of_nat 17-6-8*Z.of_nat (4-2)) with 46.
 change (Z.of_nat (4-2)) with 2. change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)), !Z.pow_add_r by lia.
 rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
Lemma gates_exactL k q :
 (5<=k)%nat -> (lin3h05_origin.first_dateO true k<=q+2)%nat ->
 (gates k (17+8*(q+2)) (2+2*(q+2)) <-> turnsOKL k q=true).
Proof.
 intros K L.
 rewrite (gates_test k _ _ ltac:(lia) (lin3h05_origin.current_rangeO true k _ L)).
 change (lin3h05_origin.indexO true (q+2)) with (17+8*(q+2))%nat.
 change (lin3h05_origin.countO true (q+2)) with (2+2*(q+2))%nat.
 unfold turnsOKL,chargeL,measuredL. rewrite Z.ltb_lt,meter_formulaL. reflexivity.
Qed.
Local Transparent pK.
Lemma count_gen (o:bool) n Q : (8*Q+45<=kL (S n))%nat -> (2*lin3h05_origin.pairsO o (S Q)<=cntA (S n) o)%nat.
Proof.
 intro H. unfold lin3h05_origin.pairsO.
Local Transparent cntA.
unfold cntA.
Local Opaque cntA.
destruct o;cbn [origin];destruct (Nat.even (S n));lia.
Qed.
Definition lastTurnL k := lin3e653_find.boundary_at (turnsOKL k) (P0K k).
End lin3h92_meter.

Module lin3x03_site.
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3e20_zone lin3h15_base lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Section Site.
Variables (n:nat) (CR:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (markerAt 2 CR).
Hypothesis K : 5<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis First : lin3h68_root.rootFirstL true ka CR.
Lemma over_date : lin3h68_root.firstOverL true ka CR.
Proof. exact (conj Lim Over). Qed.
Lemma root_longU : lin3e665_align.durable d0 r0 CR.
Proof.
 assert (K7:5<=ka) by (clear - K;lia).
 intros v i L J B.
 pose proof (lin3h70_root.bottom_ageL true ka CR K7 over_date) as Age.
 destruct (lin3e323_land.bottom_ledger ka 3 ltac:(clear - K;lia)) as (_ & _ & _ & Act & _).
 apply Act;[|exact B].
 rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
 pose proof (Nat.Div0.mul_div_le CR 2) as H.
 assert (I1:i<S v) by (clear - L J H;lia).
 assert (I2: @lin3h15_base.first_date true ka+S i<=S v) by (clear - L J Age H;lia).
 exact (proj2 (@lin3h15_e504_class.marker_class true ka (S v) i ltac:(clear - K;lia) I1) I2).
Qed.
Theorem root_keepU (t:nat) : lin3e716_iter.canKeep d0 r0 (CR+t) (savedCount d0 r0 CR mR t).
Proof.
 assert (K7:5<=ka) by (clear - K;lia).
 destruct (lin3h70_root.root_onceL true ka CR 0 K7 over_date First) as (Fit & Win). cbv zeta in Fit,Win.
 destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 pose proof (lin3e675_turn.turn_forces _ _ _ Rap
   (lin3e675_zero.all_turns d0 r0 0 CR _ V eq_refl Rap Win CR ltac:(clear;lia))) as F.
 exact (lin3e716_iter.keep_later d0 r0 CR mR 0 V eq_refl Rap root_longU
   ltac:(unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (CR+1) 2) as HH;clear - HH;lia)
   Fit F (lin3h70_root.root_marksL true ka CR K7 over_date) t).
Qed.
Lemma date_early : lin3h05_origin.first_dateO true ka<=CR.
Proof.
 pose proof (lin3h70_root.bottom_ageL true ka CR K over_date) as A.
 unfold lin3h15_base.first_date in A. change (@lin3h15_base.irr true) with true in A. clear - A. lia.
Qed.
Lemma free_split (FbN:N) R j z (c:Q*tape) T w :
 lin3h07_young.freeAtT n FbN R j z c -> runsZ up z R=runsZ up w T -> lin3h07_young.freeAtT n FbN T j w c.
Proof. intros H E. unfold lin3h07_young.freeAtT,lin3h05_origin.freeAtO,lin3e20_zone.denZ in *. cbv zeta in *. rewrite <-E. exact H. Qed.
End Site.
End lin3x03_site.

Module lin3h90_root.
Import Znumtheory Zpow_facts lin3h15_e504_hist lin3h15_base.
Local Open Scope nat_scope.
Lemma bottom_writesL (b:lin3h15_base.Line) k u m :
 5<=k -> 0<u -> lin3e594_prefix.saved (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due b k 0) u m
   = @lin3h15_e504_class.writes b k u m.
Proof.
 intros K U. unfold lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3h15_e504_class.writes. apply map_ext. intro i.
 transitivity (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due b k 0) (u-1) i).
 { reflexivity. }
 rewrite lin3h70_root.bottom_priceL by exact K. replace (S (u-1)) with u by lia. reflexivity.
Qed.
End lin3h90_root.
