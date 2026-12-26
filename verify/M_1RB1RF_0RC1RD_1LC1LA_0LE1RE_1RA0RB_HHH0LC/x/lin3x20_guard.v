From L3 Require lin3e38_lvl lin3e39_inst lin3e41_tow lin3e565_seed lin3e714_train lin3e716_iter lin3e725_tag lin3f10_guard lin3f27_link lin3i38_kept lin3i41_prices lin3i42_link lin3i43_rows lin3i43_slots lin3v11_tie lin3v11_tierows lin3w01_ties lin3w03_size lin3x14_guard lin3x17_c_i41_prices lin3x17_c_i43_slots lin3x17_c_w08_guard lin3x17_c_x12_guard lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f10_guard lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e38_lvl.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation PL := lin3e38_lvl.PL.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation cutFields := lin3i38_kept.cutFields.
From L3 Require Import lin3x14_guard lin3x17_c_x12_guard.
Unset Lia Cache.
Unset Nia Cache.
Definition midF (fr:lin3f27_link.front) := match fr with F1 => F1 | _ => FE end.
Definition tieFront3 (q:nat) (fr:lin3f27_link.front) := match q,midF fr with
 | 0%nat,g => g | 1%nat,F1 => FE | 1%nat,_ => FV | 2%nat,F1 => FV | _,_ => F1 end.
Section Coord.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (h q:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x (8+4*h+q) (5+2*h).
Hypothesis Q3 : (q<=3)%nat.
Local Notation r := (x 0%nat).
Local Notation u := (thirdDate h+q)%nat.
Lemma gaps_mid fr : lin3i42_link.gapsG (fr,3%nat) (u/2)=(midF fr,3%nat) /\ lin3i42_link.gapsOKG (fr,3%nat) (u/2).
Proof.
 assert (H:(1<=u/2)%nat) by (apply lin3w01_ties.half_pos;unfold thirdDate;clear;lia). revert H. generalize (u/2)%nat. intros c H.
 destruct c as [|c];[exfalso;clear - H;lia|]. destruct fr;(split;[reflexivity|cbn;auto]).
Qed.
Lemma slot_mid fr : lin3v11_tie.botOKG2 (dP d) (midF fr,3%nat) (cutFields d r h q) /\
 lin3v11_tie.botG2 (midF fr,3%nat) (cutFields d r h q)=(tieFront3 q fr,3%nat).
Proof.
 pose proof (lin3x17_c_x12_guard.slot_any k i d W x h q Hk El Ek Ep R Q3) as B.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 pose proof (lin3i43_slots.coord_lam d i El) as L.
 assert (M:midF fr=FE \/ midF fr=F1) by (destruct fr;auto).
 destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in B |- *. rewrite lin3i41_prices.fields_none in B |- *. unfold tieFront3. destruct B as (T & _).
   destruct M as [-> | ->];(split;[split;[exact T|exact I]|reflexivity]). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in B,R |- *. pose proof (proj2 (lin3x17_c_i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(clear;lia) ltac:(clear;lia))) as Rn.
   rewrite (lin3i41_prices.fields_fee d r h L) in B |- *. unfold tieFront3,lin3v11_tie.botOKG2,lin3v11_tie.botG2,lin3i42_link.botOKG,lin3i42_link.botG in *.
   destruct B as (_ & _ & B3 & B4). rewrite Rn.
   destruct M as [-> | ->];(split;[split;[reflexivity|split;[discriminate|split;[exact B3|exact B4]]]|reflexivity]). }
 assert (S:exists n G a g,cutFields d r h q=(n,G,a,Some g) /\ match a with None=>q=2%nat | Some _=>q=3%nat end).
 { destruct (Nat.eq_dec q 2) as [E|N2].
   - rewrite E. rewrite (lin3i41_prices.fields_word d r h L). do 4 eexists. split;[reflexivity|reflexivity].
   - assert (E:q=3%nat) by (clear - Q3 N0 N1 N2;lia). rewrite E. rewrite (lin3i43_slots.fields_pair d r h L). do 4 eexists. split;[reflexivity|reflexivity]. }
 destruct S as (n & G & a & g & Ef & Eq). rewrite Ef in B |- *. destruct (lin3v11_tierows.slot_F1 _ _ _ _ _ B P4) as (B1 & F).
 destruct M as [E | E];unfold tieFront3;rewrite E.
 - split;[exact (lin3v11_tie.botOK_2 _ _ _ B)|]. rewrite (lin3v11_tie.botG_2 _ _ _ B). destruct a;rewrite Eq;reflexivity.
 - split;[exact B1|]. rewrite F. destruct a;rewrite Eq;reflexivity.
Qed.
Theorem tie_free3 mg fr : 1<=mg<=1000 -> free2G mg d r u u (cutFields d r h q) (fr,3%nat) (tieFront3 q fr,3%nat).
Proof.
 intro Mg. destruct (gaps_mid fr) as (Eg & Og). destruct (slot_mid fr) as (Bg & Fb).
 assert (R0:lin3f10_guard.rOK mg) by (unfold lin3f10_guard.rOK;clear - Mg;lia). assert (R1:lin3f10_guard.rOK (mg+1)) by (unfold lin3f10_guard.rOK;clear - Mg;lia).
 assert (Pf:lin3e725_tag.pricesFit d r u (u/2)).
 { apply (lin3x17_c_i41_prices.rect_fit d W x _ _ R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) u);[unfold thirdDate;clear;lia|].
   unfold thirdDate. apply (Nat.le_trans _ ((1+(6+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Q3;lia|]. rewrite Nat.div_add by discriminate. change (1/2)%nat with 0%nat. clear. lia. }
 split.
 - intros lo hi Lo Hi. pose proof (lin3w03_size.tie_grow d r u) as G.
   apply lin3v11_tierows.guard_tie2;[exact R0|exact R1|exact (lin3x17_c_w08_guard.p128 d W x _ _ R)|exact Pf|exact Og|rewrite Eg;exact Bg|exact Lo|].
   revert Hi G. generalize (rowGrow d r u u) (limit (dP d)). clear. intros. lia.
 - unfold lin3v11_tierows.rowFrontG2. rewrite Nat.sub_diag.
   change (lin3e716_iter.savedCount d r u (u/2) 0) with (u/2)%nat. cbn [lin3i42_link.midG]. rewrite Eg. exact Fb.
Qed.
End Coord.
