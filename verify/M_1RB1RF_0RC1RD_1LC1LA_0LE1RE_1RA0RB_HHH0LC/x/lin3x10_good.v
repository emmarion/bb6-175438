From L3 Require lin3b1_jump lin3e108_end lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e288_reserve lin3e28_crit lin3e28_merge lin3e35_cst lin3e35_kap lin3e38_lvk lin3e38_sz lin3e41_tow lin3e42_fast lin3e695_base lin3e695_drop lin3e716_rear lin3e82_word lin3e9_inv lin3e9_unit lin3h15_base lin3h15_e504_class lin3h17_e546_gate lin3h68_root lin3h70_root lin3h92_meter lin3x08_ready lin3x08_root lin3x10_contact lin3x10_leanroot lin3x10_mergeroot lin3x10_num lin3x10_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e35_cst.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e82_word lin3b1_jump lin3e221_loop lin3e223_place lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3h15_base lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation up n := (upperP (level n)).
Definition mergeWin (n C:nat) : Prop :=
 let P:=up n in let K:=P-1 in let x:=lin3x10_mergeroot.priceAt n C in
 let r:=lin3x10_contact.evenRest P K x in let D:=lin3x10_contact.mergeOffset P K x in let T:=(AP K-(r-2))%Z in
 lin3e716_rear.fall (low n) x=K /\
 (8*(Z.of_nat K+2)<=D)%Z /\ (15*D<=112*4^Z.of_nat K)%Z /\
 (exists ent k0 jw,lin3e28_merge.mwin ent K k0 jw (Z.to_N (D mod 4^Z.of_nat (S (S jw))))=true) /\
 (r mod 4=2)%Z /\ (0<=T<4^Z.of_nat (S K))%Z /\ (T mod 4=0)%Z /\ (exists j,j<=K /\ lin3e28_crit.crB K j (Z.to_N T)=true).
Lemma win_drop n C g : 7<=level n -> 0<C -> C mod 2=1 -> lin3h68_root.firstOverL true (level n) C -> lin3x10_root.leanAtRoot n C ->
 mergeWin n C -> (1200*(4^Z.of_nat (up n-1)*4^Z.of_nat (up n-1))+4100<=Z.of_N g)%Z ->
 lin3x10_contact.mergeDrop (low n) (lin3x10_mergeroot.priceAt n C) g (up n-1).
Proof.
 intros K7 C0 Odd F Pr (Fa & Lo & Hi & Wm & R4 & HT & T4 & (j & Hj & Wj)) Hg.
 pose proof (proj1 (proj1 (lin3e42_fast.regA_PL (level n) 1 ltac:(clear - K7;lia)))) as Big. change (976<=up n) in Big.
 set (P:=up n) in *. set (x:=lin3x10_mergeroot.priceAt n C) in *.
 assert (EP:exists K,P=S K /\ 975<=K) by (exists (P-1);clear - Big;lia). destruct EP as (K & EP & BK).
 replace (P-1) with K in * by (clear - EP;lia).
 assert (K1:1<=K) by (clear - BK;lia).
 assert (X0:(975*100<=100*Z.of_nat K)%Z) by (clear - BK;lia).
 pose proof (lin3e38_lvk.p4_lin K ltac:(clear - BK;lia)) as Pl.
 set (r:=lin3x10_contact.evenRest P K x) in *.
 assert (Rb:(9*Z.of_nat K+110<=r)%Z).
 { unfold lin3x10_contact.mergeOffset in Lo. fold r in Lo. rewrite (lin3x10_num.offset_gen K (r+6) K1) in Lo.
   pose proof (lin3e35_cst.kapG_le 1 (S K)) as B1. pose proof (lin3e35_cst.kapG_le 3 K) as B3.
   revert Lo Pl B1 B3. generalize (4^Z.of_nat K)%Z. clear - BK. intros. lia. }
 assert (R0:(0<=r)%Z) by (clear - Rb;lia).
 unfold lin3x10_contact.mergeDrop. cbv zeta. change (dP (low n)) with P. fold r.
 split;[exact EP|]. split;[clear - BK;lia|]. split.
 { pose proof (LpN_lin K) as L. clear - L BK. lia. }
 split.
 { destruct (lin3e695_drop.aligned_drop (low n) x (lin3e695_base.root_lined (level n) K7)) as [_ Dr].
   - unfold x,lin3x10_mergeroot.priceAt. pose proof (lin3h70_root.bottom_ageL true (level n) C K7 F) as Age.
     pose proof (Nat.Div0.mul_div_le (C+1) 2) as X.
     rewrite lin3h70_root.bottom_priceL by (clear - K7;lia).
     assert (J:markerAt 2 C<S C) by (unfold lin3e259_index.markerAt;clear - X;lia).
     assert (Y:@lin3h15_base.first_date true (level n)+S (markerAt 2 C)<=S C).
     { unfold lin3e259_index.markerAt. revert Age X. generalize (@lin3h15_base.first_date true (level n)), ((C+1)/2). clear. intros. lia. }
     exact (proj2 (@lin3h15_e504_class.marker_class true (level n) (S C) (markerAt 2 C) ltac:(clear - K7;lia) J) Y).
   - exact Pr.
   - unfold lin3e716_rear.fall in Fa. rewrite Fa in Dr. exact Dr. }
 split;[exact R0|]. split.
 { apply (lin3x10_num.evland_win K (Z.to_N r) j ltac:(clear - BK;lia) Hj).
   - apply N2Z.inj. rewrite N2Z.inj_mod,Z2N.id by exact R0. exact R4.
   - clear - Rb R0. lia.
   - rewrite Z2N.id by exact R0. exact HT.
   - rewrite Z2N.id by exact R0. exact T4.
   - rewrite Z2N.id by exact R0. exact Wj. }
 split;[exact Lo|]. split;[exact Hi|]. split;[exact Wm|].
 pose proof (lin3x10_num.cost_small K (r+6) ltac:(clear - BK;lia) ltac:(clear - R0;lia) Hi) as Cs.
 assert (Q0:(0<=4^Z.of_nat K*4^Z.of_nat K)%Z) by (clear;apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 split;[clear - Hg Q0;lia|clear - Hg Cs;lia].

 Local Opaque L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3x10_contact.evenRest L3.lin3x10_contact.mergeOffset L3.lin3e28_merge.mwin L3.lin3x10_even.EvLand L3.lin3e573_order.valueAt L3.lin3e259_index.markerAt L3.lin3e678_scale.dropScale L3.lin3e108_end.UKg L3.lin3b1_jump.LpN Z.pow L3.lin3h15_base.first_date L3.lin3e675_drop.dropAt L3.lin3x10_contact.wordCost.
 Qed.
Local Transparent L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3x10_contact.evenRest L3.lin3x10_contact.mergeOffset L3.lin3e28_merge.mwin L3.lin3x10_even.EvLand L3.lin3e573_order.valueAt L3.lin3e259_index.markerAt L3.lin3e678_scale.dropScale L3.lin3e108_end.UKg L3.lin3b1_jump.LpN Z.pow L3.lin3h15_base.first_date L3.lin3e675_drop.dropAt L3.lin3x10_contact.wordCost.
Lemma fee_large P G a : lin3e42_fast.RegA P -> lin3e288_reserve.rich P G -> (0<=a)%Z ->
 (1200*(4^Z.of_nat (P-1)*4^Z.of_nat (P-1))+4100<=Z.of_N (lin3e288_reserve.hold P G a))%Z.
Proof.
 intros R H A. pose proof (proj1 (proj1 R)) as P0. assert (P1:1<=P) by (clear - P0;lia).
 pose proof (lin3e38_sz.KR_R P (proj1 R)) as Ek. pose proof (lin3e108_end.KR_UKg P P1) as B.
 assert (U:lin3e108_end.UKg P=lin3e227_upper.tollL P) by exact (lin3e108_end.UKg_C P).
 pose proof (lin3e38_sz.L_A P (proj1 R)) as L. pose proof (lin3e38_sz.A_big P (proj1 R)) as Bg.
 unfold lin3e288_reserve.rich in H. rewrite lin3x10_leanroot.p4_pow in H.
 unfold lin3e288_reserve.hold,gz.
 assert (E:(4^Z.of_nat P=4*4^Z.of_nat (P-1))%Z).
 { rewrite <-Z.pow_succ_r by lia. f_equal. clear - P0. lia. }
 revert Ek B U L Bg H E. generalize (4^Z.of_nat P)%Z, (4^Z.of_nat (P-1))%Z, (Z.of_N (LpN P)), (KR P), (lin3e108_end.UKg P), (lin3e227_upper.tollL P).
 intros X Y l k u t Ek B U L Bg H E.
 assert (Z1:(1000000*X<=X*X)%Z) by (clear - Bg;nia).
 assert (Z2:(X*X=16*(Y*Y))%Z) by (rewrite E;ring).
 assert (V:(1200*(Y*Y)+4100<=Z.of_N G-4+4*a-k-t)%Z) by (clear - Ek B U L Bg H Z1 Z2 A;lia).
 assert (Yp:(0<=Y*Y)%Z) by (clear;nia). unfold lin3e9_inv.gz. rewrite Z2N.id;[exact V|clear - V Yp;lia].
Qed.
Definition mergeRootW (n m:nat) : Prop :=
 (forall Q,Q<4*m+13 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (4*m+13) /\
 4*m+14<lastTurnL (level n) /\ lin3x10_root.leanAtRoot n (4*m+13) /\ mergeWin n (4*m+13).
Theorem mergeW_root n m : 7<=level n -> level n<=16*m+43 -> mergeRootW n m ->
 exists g,lin3x10_mergeroot.mergeRootAt n m (up n-1) g.
Proof.
 intros K7 HD (Lim & Over & Late & Pr & Wn).
 assert (Ec:4*m+13=2*(2*m+4+2)+1) by (clear;lia).
 destruct (lin3x08_root.occ_slot n m K7 HD ltac:(rewrite <-Ec;exact Lim)) as (a & A0 & Ri & Er). rewrite <-Ec in Er.
 eexists. split;[exact Lim|]. split;[exact Over|]. split;[exact Pr|]. split;[exact Late|]. split;[exact Er|].
 apply win_drop;[exact K7|clear;lia| |split;[exact Lim|exact Over]|exact Pr|exact Wn|].
 - replace (4*m+13) with (1+(2*m+6)*2) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity.
 - exact (fee_large _ _ a (lin3e42_fast.regA_PL (level n) 1 ltac:(clear - K7;lia)) Ri A0).
Qed.
Lemma mergeW_ready n m : 7<=level n -> level n<=16*m+43 -> mergeRootW n m -> lin3x08_ready.rootReady n (4*m+14).
Proof. intros K7 HD MR. destruct (mergeW_root n m K7 HD MR) as (g & MG). exact (lin3x10_mergeroot.merge_ready n m _ g K7 MG). Qed.
