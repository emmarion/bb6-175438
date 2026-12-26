From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e270_range lin3e27_geo lin3e318_three lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e584_row lin3e648_wide lin3e658_general lin3e695_drop lin3e695_line lin3e9_inv lin3f27_fold lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h42_rect lin3h78_wide lin3h85_turn lin3h87_two lin3i27_grow lin3i31_tower lin3i35_chain lin3i35_ten lin3i36_line lin3i36_visit lin3i37_inst lin3i38_kept lin3w09_cut lin3w09_rect.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_inv lin3e221_loop lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h42_rect.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation callV := lin3i36_line.callV.
Local Notation callG := lin3i36_line.callG.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation compatible := lin3e579_class.compatible.
Local Notation rapid := lin3e318_three.rapid.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation profile := lin3e584_row.profile.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Unset Lia Cache.
Unset Nia Cache.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation d2 := (lin3e41_fin.d3K (level 13) 25 25 0).
Local Notation ds := (dscG (level 13)).
Local Notation bT := (lin3i27_grow.baseT 13 d2 ds).
Local Notation lowD := (lin3i27_grow.lowD d2 ds).
Local Notation lowR := (lin3i27_grow.lowR 13 d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level 13) 0).
Notation h17 := (4096*52+2386).
Notation g6 := (4*h17+18).
Notation g5 := (4*g6+99).
Notation g4 := (4*g5+1455).
Notation g3 := (4*g4+(4096*5+2627)).
Notation g2x := (4*g3+(4096*90+1711)).
Notation m17 := (4*S g2x+(4096*1458+3571)).
Definition Hf17 (j:nat) : nat := match j with 0 => g3 | 1 => g4 | 2 => g5 | 3 => g6 | _ => h17 end.
Definition qf17 (j:nat) : nat := match j with 2 => 3 | 4 => 3 | _ => 0 end.
Definition rows17 : Prop :=
 (exists W U K, lin3h42_rect.rowRect d2 W (fun u:nat=>@lin3h22_values.amountAt true (level 13) u) U K /\
   7+4*S g2x<=U /\ 3+2*S g2x<=K) /\
 (rowPrice d2 amK (8+4*S g2x)<=4^Z.of_nat (dP d2))%Z /\
 (tollL (dP d2)<=rowPrice d2 amK (thirdDate (S g2x)))%Z /\
 (forall j, j<=4 -> exists W U K, lin3h42_rect.rowRect (ds j) W (childClock (lowD j) (lowR j)) U K /\
   8+4*Hf17 j+qf17 j<=U /\ 5+2*Hf17 j<=K) /\
 (forall j, j<=4 -> (tollL (dP (ds j))<=rowPrice (ds j) (bT j) (thirdDate (Hf17 j)+qf17 j))%Z).
Definition ws17 : list lin3f27_fold.rowD :=
 [(d2,amK,thirdDate (S g2x)+0,m17,cutFields d2 amK (S g2x) 0);
  (ds 0,bT 0,thirdDate g3+0,S g2x,cutFields (ds 0) (bT 0) g3 0);
  (ds 1,bT 1,thirdDate g4+0,g3,cutFields (ds 1) (bT 1) g4 0);
  (ds 2,bT 2,thirdDate g5+3,g4,cutFields (ds 2) (bT 2) g5 3);
  (ds 3,bT 3,thirdDate g6+0,g5,cutFields (ds 3) (bT 3) g6 0);
  (ds 4,bT 4,thirdDate h17+3,g6,cutFields (ds 4) (bT 4) h17 3)].
Local Notation tower17 := [(d2,amK);(ds 0,bT 0);(ds 1,bT 1);(ds 2,bT 2);(ds 3,bT 3);(ds 4,bT 4)].
Lemma K17 : 9<=level 13<=17.
Proof. unfold level. lia. Qed.
Lemma facts17 j : j<=5 ->
 dlam (ds j)=lamT (S (S j)) /\ rapid (ds j) /\ linedUp (ds j) /\ compatible (ds j) /\ dh (ds j)<=40.
Proof.
 intro H. pose proof K17 as K. destruct j as [|z].
 - split;[reflexivity|]. split;[exact (lin3h78_wide.rapid_e4 (level 13) 0 ltac:(lia))|].
   split;[exact (lin3h85_turn.lined_e4 (level 13) 0 ltac:(lia))|].
   split;[exact (lin3h85_turn.compatible_e4 (level 13) 0 ltac:(lia))|]. change (dh (ds 0)) with (level 13+9). unfold level. lia.
 - assert (E:ds (S z)=profile (level 13) z).
   { do 5 (destruct z as [|z];[reflexivity|]). exfalso. lia. }
   rewrite E. split;[reflexivity|].
   destruct (lin3e658_general.broad_profile (level 13) z ltac:(lia) ltac:(unfold level;lia)) as (_ & Ra & _).
   split;[exact Ra|]. split;[exact (lin3e695_line.profiles_lined (level 13) z ltac:(lia) ltac:(unfold level;lia))|].
   split;[exact (proj2 (proj2 (lin3e648_wide.profiles (level 13) z ltac:(lia) ltac:(unfold level;lia))))|].
   change (dh (profile (level 13) z)) with (lin3e270_range.span (level 13) (lin3e584_row.rowIndex z)).
   unfold lin3e270_range.span,lin3e584_row.rowIndex,level. lia.
Qed.
Lemma size17 j : j<=30 -> Pnx (dP (ds j))=dP (ds (S j)).
Proof. intro H. exact (eq_sym (proj1 (lin3i35_ten.dsc_chain (level 13) j K17 H))). Qed.
Lemma link17 j i : j<=30 -> childClock (ds j) (bT j) i=rowIn (ds (S j)) (bT (S j)) i.
Proof. intro H. symmetry. exact (lin3i35_chain.clock_link (ds j) (ds (S j)) (bT j) i (lin3i35_ten.dsc_chain (level 13) j K17 H)). Qed.
Lemma chain17 : lin3e41_tow.ChD d2 (ds 0).
Proof. exact (lin3e41_fin.ch34_K (level 13) 25 25 0 (level 13+9) (S (level 13+9)) 0 ltac:(unfold level;lia)). Qed.
Lemma two17 i : childClock d2 amK i=rowIn (ds 0) (bT 0) i.
Proof. symmetry. exact (lin3i35_chain.clock_link d2 (ds 0) amK i chain17). Qed.
Lemma compatible17 : compatible d2.
Proof.
 split;[exact (lin3e579_speed.scale_even 1)|].
 assert (R:(0<=dc d2<mZ (dh d2))%Z).
 { change (dc d2) with (lin3e40_l3.c3h (level 13)). change (dh d2) with (level 13+7). vm_compute. split;[discriminate|reflexivity]. }
 split;[exact R|].
 unfold lin3e573_order.capital,lin3e27_geo.vL. change (dlam d2) with (lamT 1). change (dkap d2) with (kapT (level 13) 1).
 change (dc d2) with (lin3e40_l3.c3h (level 13)). change (dh d2) with (level 13+7).
 rewrite Z.add_comm. exact (lin3e41_fin.hres3_T (level 13) ltac:(unfold level;lia)).
Qed.
Lemma below17 : Pnx (upperP (level 13))=dP d2.
Proof. exact (eq_sym (lin3h87_two.e2_next (level 13))). Qed.
Lemma age17 d i h q : dh d<=40 -> 100<=h -> S (dh d)<=lin3e579_speed.speed i*((thirdDate h+q)-(thirdDate h+q)/2).
Proof. intros H Hh. apply (lin3i37_inst.age_big d i _ H). unfold thirdDate. clear - Hh. lia. Qed.
Lemma date17 a c : 100<=c -> thirdDate a+0<4*a+c.
Proof. unfold thirdDate. lia. Qed.
Lemma date17q a c : 13<=c -> thirdDate a+3<4*a+c.
Proof. unfold thirdDate. lia. Qed.
Section Rows17.
Hypothesis Lim : forall Q, Q<=4*m17+11 -> RLt (level 13) Q.
Hypothesis N17 : rows17.
Lemma call17 v : v<m17 -> callG 13 v=rowIn d2 amK v.
Proof.
 intro H. refine (lin3i37_inst.call_input (level 13) 25 25 0 v ltac:(clear;unfold level;lia) (Lim (4*S (S v)+3) _)).
 revert H. generalize m17. clear. intros M H. lia.
Qed.
Lemma rect17 j : j<=4 -> exists W x U K, lin3h42_rect.rowRect (ds j) W x U K /\ x 0=bT j /\
 8+4*Hf17 j+qf17 j<=U /\ 5+2*Hf17 j<=K.
Proof.
 intro H. destruct (proj1 (proj2 (proj2 (proj2 N17))) j H) as (W & U & K & R & HU & HK). exists W,(childClock (lowD j) (lowR j)),U,K.
 split;[exact R|]. split;[symmetry;exact (lin3i27_grow.baseT_low 13 d2 ds j)|exact (conj HU HK)].
Qed.
Lemma row17 j P g l h ws mA : j<=4 -> P=dP (ds j) -> (forall v,v<mA -> g v=rowIn (ds j) (bT j) v) ->
 cutsL (Pnx (dP (ds j))) (childClock (ds j) (bT j)) l h (Hf17 j) (Hf17 j) ws -> 100<=Hf17 j -> thirdDate (Hf17 j)+qf17 j<mA ->
 cutsL P g ((ds j,bT j)::l) h mA mA ((ds j,bT j,thirdDate (Hf17 j)+qf17 j,mA,cutFields (ds j) (bT j) (Hf17 j) (qf17 j))::ws).
Proof.
 intros J EP Eg C Big Lt. destruct (rect17 j J) as (W & x & U & K & R & E & HU & HK).
 destruct (facts17 j ltac:(clear - J;lia)) as (L & Ra & Li & Co & Dh).
 pose proof (proj2 (proj2 (proj2 (proj2 N17))) j J) as T.
 assert (Q3:qf17 j<=3) by (clear;do 5 (destruct j as [|j];[cbn;repeat constructor|]);cbn;repeat constructor).
 exact (lin3w09_rect.ck_paidL P g (ds j) (bT j) W x U K l h (Hf17 j) mA mA (S (S j)) (qf17 j) ws R E EP Eg C Q3 HU HK L Ra Li Co
   (age17 _ _ _ _ Dh Big) T Lt (le_n _)).
Qed.
Theorem seventeen_cutsL : cutsL (Pnx (upperP (level 13))) (callG 13) tower17 h17 m17 m17 ws17.
Proof.
 destruct N17 as ((W2 & U2 & K2 & R2 & HU2 & HK2) & Low & T2 & _).
 assert (Dh2:dh d2<=40) by (change (dh d2) with (level 13+7);unfold level;clear;lia).
 
 Local Opaque Nat.add Nat.mul Nat.add Nat.mul L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e573_order.valueAt L3.lin3e570_row.rowPrice L3.lin3e570_row.rowIn L3.lin3i38_kept.cutFields.
 unfold ws17.
 apply (lin3w09_rect.ck_lean _ _ d2 amK W2 _ U2 K2 _ h17 g2x m17 m17 1 _ R2 eq_refl below17 call17);
  [|exact HU2|exact HK2|reflexivity|exact (lin3e318_three.middle_rapid (level 13) 25 25 0 ltac:(clear;unfold level;lia))
   |exact (lin3i37_inst.lined_d3 (level 13) 25 25 0 ltac:(clear;unfold level;lia))|exact compatible17
   |apply (lin3i37_inst.age_big d2 1 _ Dh2);clear;lia|exact Low|exact T2
   |rewrite <-(Nat.add_0_r (thirdDate _));apply date17;clear;lia|apply le_n].
 apply (row17 0 _ _ _ _ _ (S g2x));[clear;lia|exact (eq_sym (proj1 chain17))|exact (fun v _=>two17 v)| |cbn [Hf17];clear;lia
   |cbn [Hf17 qf17];apply Nat.lt_lt_succ_r;apply date17;clear;lia].
 cbn [Hf17 qf17].
 apply (row17 1 _ _ _ _ _ g3);[clear;lia|exact (size17 0 ltac:(clear;lia))|exact (fun v _=>link17 0 v ltac:(clear;lia))| |cbn [Hf17];clear;lia
   |cbn [Hf17 qf17];apply date17;clear;lia].
 cbn [Hf17 qf17].
 apply (row17 2 _ _ _ _ _ g4);[clear;lia|exact (size17 1 ltac:(clear;lia))|exact (fun v _=>link17 1 v ltac:(clear;lia))| |cbn [Hf17];clear;lia
   |cbn [Hf17 qf17];apply date17q;clear;lia].
 cbn [Hf17 qf17].
 apply (row17 3 _ _ _ _ _ g5);[clear;lia|exact (size17 2 ltac:(clear;lia))|exact (fun v _=>link17 2 v ltac:(clear;lia))| |cbn [Hf17];clear;lia
   |cbn [Hf17 qf17];unfold thirdDate;clear;lia].
 cbn [Hf17 qf17].
 apply (row17 4 _ _ _ _ _ g6);[clear;lia|exact (size17 3 ltac:(clear;lia))|exact (fun v _=>link17 3 v ltac:(clear;lia))| |cbn [Hf17];clear;lia
   |cbn [Hf17 qf17];apply date17q;clear;lia].
 cbn [Hf17 qf17]. apply lin3w09_cut.cl_nil. apply le_n.
Qed.
Local Transparent Nat.add Nat.mul Nat.add Nat.mul L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e573_order.valueAt L3.lin3e570_row.rowPrice L3.lin3e570_row.rowIn L3.lin3i38_kept.cutFields.
Theorem seventeen_tower :
 towerV tower17 (Pnx (upperP (level 13))) (callG 13) m17 (Pnx (dP (ds 4))) (childClock (ds 4) (bT 4)) h17.
Proof.
 destruct (proj1 N17) as (W2 & U2 & K2 & R2 & HU2 & HK2).
 destruct (rect17 0 ltac:(clear;lia)) as (W3 & x3 & U3 & K3 & Rc3 & E3 & HU3 & HK3).
 destruct (rect17 1 ltac:(clear;lia)) as (W4 & x4 & U4 & K4 & Rc4 & E4 & HU4 & HK4).
 destruct (rect17 2 ltac:(clear;lia)) as (W5 & x5 & U5 & K5 & Rc5 & E5 & HU5 & HK5).
 destruct (rect17 3 ltac:(clear;lia)) as (W6 & x6 & U6 & K6 & Rc6 & E6 & HU6 & HK6).
 destruct (rect17 4 ltac:(clear;lia)) as (W7 & x7 & U7 & K7 & Rc7 & E7 & HU7 & HK7).
 
 Local Opaque Nat.add Nat.mul Nat.add Nat.mul L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e573_order.valueAt L3.lin3e570_row.rowPrice L3.lin3e570_row.rowIn L3.lin3i38_kept.cutFields.
 cbn [Hf17 qf17] in HU3,HK3,HU4,HK4,HU5,HK5,HU6,HK6,HU7,HK7.
 apply (lin3i37_inst.tv_rect' d2 amK W2 _ U2 K2 _ _ _ m17 g2x _ _ _ R2 eq_refl below17 call17);
  [unfold thirdDate;clear;lia|clear - HU2;lia|clear - HK2;lia|].
 apply (lin3i37_inst.tv_rect' (ds 0) (bT 0) W3 x3 U3 K3 _ _ _ g2x g3 _ _ _ Rc3 E3 (eq_sym (proj1 chain17)) (fun v _=>two17 v));
  [unfold thirdDate;clear;lia|clear - HU3;lia|clear - HK3;lia|].
 apply (lin3i37_inst.tv_rect' (ds 1) (bT 1) W4 x4 U4 K4 _ _ _ g3 g4 _ _ _ Rc4 E4 (size17 0 ltac:(clear;lia)) (fun v _=>link17 0 v ltac:(clear;lia)));
  [unfold thirdDate;clear;lia|clear - HU4;lia|clear - HK4;lia|].
 apply (lin3i37_inst.tv_rect' (ds 2) (bT 2) W5 x5 U5 K5 _ _ _ g4 g5 _ _ _ Rc5 E5 (size17 1 ltac:(clear;lia)) (fun v _=>link17 1 v ltac:(clear;lia)));
  [unfold thirdDate;clear;lia|clear - HU5;lia|clear - HK5;lia|].
 apply (lin3i37_inst.tv_rect' (ds 3) (bT 3) W6 x6 U6 K6 _ _ _ g5 g6 _ _ _ Rc6 E6 (size17 2 ltac:(clear;lia)) (fun v _=>link17 2 v ltac:(clear;lia)));
  [unfold thirdDate;clear;lia|clear - HU6;lia|clear - HK6;lia|].
 apply (lin3i37_inst.tv_rect' (ds 4) (bT 4) W7 x7 U7 K7 _ _ _ g6 h17 _ _ _ Rc7 E7 (size17 3 ltac:(clear;lia)) (fun v _=>link17 3 v ltac:(clear;lia)));
  [unfold thirdDate;clear;lia|clear - HU7;lia|clear - HK7;lia|].
 apply lin3i36_visit.tv_nil. apply le_n.
Qed.
Local Transparent Nat.add Nat.mul Nat.add Nat.mul L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e573_order.valueAt L3.lin3e570_row.rowPrice L3.lin3e570_row.rowIn L3.lin3i38_kept.cutFields.
Hypothesis Room : forall Q, Q<=4*m17+11 -> lin3h05_origin.roomAtO true 13 Q.
Theorem seventeen_visits FbN :
 visitsV (Pnx (dP (ds 4))) (childClock (ds 4) (bT 4)) h17 (stackV (callV 13 FbN) tower17).
Proof.
 apply (lin3i36_visit.tower_visits _ _ _ _ _ _ _ _ seventeen_tower).
 exact (lin3i36_line.call_visits 13 (4*m17+11) ltac:(clear;unfold level;lia) Lim Room FbN m17 (le_n _)).
Qed.
End Rows17.
