From L3 Require lin3e20_zone lin3e223_place lin3e257_gate lin3e257_measured lin3e259_index lin3e27_geo lin3e35_kap lin3e38_fin lin3e38_k2 lin3e42_fast lin3e573_order lin3e665_align lin3e669_align lin3e714_digit lin3e722_price lin3e724_tok lin3f27_link lin3h15_e504_hist lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_band lin3h17_e546_gate lin3h70_root.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3h15_e504_hist lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Lemma early_gen (k v:nat) :
 7<=k -> 2<=v -> @lin3h17_e546_gate.rootLimit true k v ->
 lin3e722_price.earlyPrice (upperP k)
   (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k v) (lin3e259_index.markerAt 2 v)).
Proof.
 intros K7 L U. assert (K6:6<=k) by lia.
 set (m:=lin3e259_index.markerAt 2 v).
 assert (J:m<v) by (unfold m,lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 assert (E:lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k v) m=
   lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) v m).
 { rewrite (lin3h70_root.bottom_priceL true k v m K6). symmetry. exact (@lin3h15_e505_pay.mark_out true k v m K6). }
 rewrite E. clear E.
 destruct (lin3h70_root.bottom_readyL true k K7) as (Vi & Ra).
 split.
 { pose proof (lin3e669_align.floor_value _ _ v m Vi ltac:(lia)) as H.
   change (lin3e38_fin.lo2K k<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) v m)%Z in H.
   unfold lin3e38_fin.lo2K in H. lia. }
 split.
 - pose proof (proj1 (@lin3h17_e546_gate.limit_iff true k v K6) U) as H.
   unfold lin3h17_e546_band.fitsLast in H. fold m in H.
   rewrite (eq_trans (lin3h70_root.bottom_priceL true k v m K6)
     (@lin3h15_e504_hist.written_value true k (S v) m K6 ltac:(lia))).
   unfold lin3e38_fin.M2K in H. unfold upperP.
   revert H. generalize (@lin3h15_e504_hist.old true k (S v) m). generalize (Pnx (PK k)). clear. intros P x H.
   pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
 - destruct v as [|v];[lia|].
   pose proof (lin3e714_digit.payment_digit k ltac:(lia)) as B.
   rewrite (lin3e665_align.aged_mark _ _ v m (proj1 Vi) ltac:(lia)).
   change ((lam2*lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) v m+kap2K k) mod 4=3)%Z.
   revert B. generalize (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) v m) (kap2K k). unfold lam2. clear. intros. lia.
Qed.
Lemma back_token (P:nat) (t:Z) : lin3e724_tok.richToken P (t-2) -> lin3e724_tok.richToken P (Z.of_N (Z.to_N t-2)).
Proof.
 intro H. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. destruct H as ((A & B) & C).
 assert (E:Z.of_N (Z.to_N t-2)=(t-2)%Z) by lia. rewrite E. exact (conj (conj A B) C).
Qed.
Lemma tops (d:nat) :
 S d=lin3e259_index.markerAt 2 (2*d+1) /\ S d=lin3e259_index.markerAt 2 (2*d+2) /\
 S (S d)=lin3e259_index.markerAt 2 (2*d+3) /\ d+2=lin3e259_index.markerAt 2 (2*(d+2)) /\
 S (d+2)=lin3e259_index.markerAt 2 (2*d+5).
Proof.
 unfold lin3e259_index.markerAt.
 repeat split;match goal with |- _=_+?a/2 =>
   pose proof (Nat.div_mod a 2 ltac:(lia));pose proof (Nat.mod_upper_bound a 2 ltac:(lia));lia end.
Qed.
Lemma refund_gen (k d:nat) :
 lin3e42_fast.RegA (upperP k) -> upperP k mod 4=0 ->
 lin3e722_price.earlyPrice (upperP k) (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k (2*d+1)) (S d)) ->
 lin3e722_price.earlyPrice (upperP k) (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k (2*d+2)) (S d)) ->
 lin3e722_price.earlyPrice (upperP k) (lin3e257_gate.outR (lin3e257_measured.lowD k 3) (@due true k (2*d+3)) (S (S d))) ->
 lin3e724_tok.richToken (upperP k) (Z.of_N (@lin3h17_e512_turn.refund true k d)).
Proof.
 intros R D A B C. apply back_token. exact (lin3e724_tok.returned_band (upperP k) _ _ _ R D A B C).
Qed.
