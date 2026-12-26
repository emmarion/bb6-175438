From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xt5_base.
From L3 Require lin3e137_cnt lin3e223_place lin3e227_upper lin3e257_measured lin3e27_geo lin3e309_factors lin3e35_kap lin3e504_hist lin3e546_gate lin3e547_product lin3e573_order lin3e668_law lin3e671_law lin3e697_power lin3e699_guard lin3e699_pin lin3e705_end lin3e787_stop lin3e83_law lin3e92_crossz lin3f27_link lin3i04_start lin3i20_start lin3i22_rear lin3i23_num lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3v23_low lin3v23_rows lin3w02_s16gen lin3w12_root lin3w12_turn lin3w13_rootg lin3w24_rootg lin3w48_c_w12_level lin3w48_c_w14_facts lin3w48_c_w17_rest lin3w48_c_w24_two lin3w48_fast lin3w48_pow lin3w57_num lin3x32_frame lin3x48_step lin3x48_switch.
Module Turn.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e137_cnt.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK P0K cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e699_pin lin3e787_stop lin3e92_crossz.
Local Open Scope Z_scope.
Local Opaque Yq pK P0K lastTurn Z.pow.
Definition p104 : nat := proj1_sig (lin3w57_num.big 87628488088983860845945869325500470712625756558540433603537413 eq_refl).
Definition q104 : nat := S p104.
Lemma p104_val : Z.of_nat p104=87628488088983860845945869325500470712625756558540433603537413.
Proof. exact (proj2_sig (lin3w57_num.big 87628488088983860845945869325500470712625756558540433603537413 eq_refl)). Qed.
Lemma q104_val : Z.of_nat q104=87628488088983860845945869325500470712625756558540433603537414.
Proof. unfold q104. rewrite Nat2Z.inj_succ,p104_val. reflexivity. Qed.
Lemma scale104 : pK 104=3153883734865644914130357599901588467883577075797694738084833959.
Proof. rewrite pK_l. vm_compute. reflexivity. Qed.
Lemma yq104 : Yq 104 20 5=21872858140413428522621029009188802367455236966533985389383286619652189450308095432617623552.
Proof. vm_compute. reflexivity. Qed.
Lemma K104 : (7<=104)%nat. Proof. repeat constructor. Qed.
Lemma sw_hi104 : lam2^87628488088983860845945869325500470712625756558540433603537416*113600813083539041021932554141386913322943823007918874994125775144988114225558732232040100308194<2^3153883734865644914130357599901588467883577075797694738084833959.
Proof. apply (lin3w48_pow.pow_lt lam2 (lin3w48_pow.lamU 0));[vm_compute;discriminate|vm_compute;discriminate|exact lin3w12_turn.lam2_up|vm_compute;reflexivity]. Qed.
Lemma sw_lo104 : 2^3153883734865644914130357599901588467883577075797694738084833959<=lam2^87628488088983860845945869325500470712625756558540433603537416*127256340615457727176505875091443846921603660013900348216299869826976389889800932262825468309202.
Proof. apply (lin3w48_pow.pow_ge lam2 (lin3w48_pow.lamD 0));[vm_compute;discriminate|exact lin3w12_turn.lam2_dn|vm_compute;reflexivity]. Qed.
Theorem switch104 : lin3x48_switch.switchTwo 104 q104.
Proof.
 unfold lin3x48_switch.switchTwo,lin3e699_pin.measured. cbv zeta.
 assert (E:Z.of_nat (q104+2)=87628488088983860845945869325500470712625756558540433603537416) by (pose proof q104_val;lia).
 rewrite E,scale104,yq104. pose proof sw_hi104 as A. pose proof sw_lo104 as B.
 set (w:=lam2^87628488088983860845945869325500470712625756558540433603537416) in *. set (a:=2^3153883734865644914130357599901588467883577075797694738084833959) in *.
 assert (W:0<w) by (apply Z.pow_pos_nonneg;[reflexivity|vm_compute;discriminate]). clearbody w a. clear E. lia.
Qed.
Lemma stop104 : chooseStop 104 q104=MergeTwo.
Proof. exact (lin3x48_switch.switch_two_stop _ _ switch104). Qed.
Theorem turn104 : lastTurn 104=q104.
Proof. apply (lin3w02_s16gen.stop_turn 104 p104 K104);fold q104;rewrite stop104;discriminate. Qed.
Lemma turn_value104 : Z.of_nat (lastTurn 104)=87628488088983860845945869325500470712625756558540433603537414.
Proof. rewrite turn104. exact q104_val. Qed.
Theorem switch_last104 : lin3x48_switch.switchTwo 104 (lastTurn 104).
Proof. rewrite turn104. exact switch104. Qed.
Lemma kL101 : Z.of_nat (lin3e137_cnt.kL 101)=788470933716411228532589399975397116970894268949423684521208436.
Proof. apply lin3e137_cnt.kL_num with (P:=102844034832575377634685573909834406561420991602098741459288064) (c:=5);vm_compute;reflexivity. Qed.
Local Transparent cntA.
Lemma cnt101 : Z.of_nat (cntA 101 false)=788470933716411228532589399975397116970894268949423684521208437.
Proof. unfold cntA. change (Nat.even 101) with false. cbv iota. rewrite Nat2Z.inj_succ,kL101. reflexivity. Qed.
Lemma u104 : Z.of_nat (lin3e705_end.turnsLeft 101 (20+4*lastTurn 104))=43721514502270170882511222685696675634944108240550107846454542.
Proof.
 assert (Ev:Nat.even (cntA 101 false)=false).
 { pose proof cnt101 as Cn. destruct (Nat.even (cntA 101 false)) eqn:D;[exfalso|reflexivity].
   apply Nat.even_spec in D. destruct D as [x Dx]. rewrite Dx in Cn. lia. }
 unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount. rewrite Ev.
 pose proof cnt101 as Cn. pose proof turn_value104 as Tv.
 revert Cn Tv. generalize (cntA 101 false) (lastTurn 104). intros c t Cn Tv.
 assert (E:Z.of_nat (c-2*(20+4*t)-1)=87443029004540341765022445371393351269888216481100215692909084) by lia.
 rewrite Nat2Z.inj_div,E. reflexivity.
Qed.
Theorem parity104 : Nat.even (lin3e705_end.turnsLeft 101 (20+4*lastTurn 104))=true.
Proof.
 pose proof u104 as V. revert V. generalize (lin3e705_end.turnsLeft 101 (20+4*lastTurn 104)). intros x V.
 destruct (Nat.even x) eqn:D;[reflexivity|exfalso]. assert (O:Nat.odd x=true) by (unfold Nat.odd;rewrite D;reflexivity).
 apply Nat.odd_spec in O. destruct O as [y Oy]. rewrite Oy in V. lia.
Qed.
End Turn.
Module Root.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product lin3e671_law lin3e697_power lin3e573_order lin3e92_crossz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate Z.pow.
From L3 Require Import lin3i04_start lin3e699_guard lin3e547_product lin3i20_start lin3i23_num.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn.
Definition a104 : nat := proj1_sig (lin3w57_num.big 42629804283579527936113609670428727605411633608292077623944321 eq_refl).
Lemma a104_val : Z.of_nat a104=42629804283579527936113609670428727605411633608292077623944321.
Proof. exact (proj2_sig (lin3w57_num.big 42629804283579527936113609670428727605411633608292077623944321 eq_refl)). Qed.
Lemma limit_number104 : paired^42629804283579527936113609670428727605411633608292077623944321*(21872858140413428522621029009188802367455236966533985389383286619652189450308095432617623552*N1)<=N2*2^3153883734865644914130357599901588467883577075797694738084833959.
Proof.
 apply (lin3w48_pow.le_bounds _ _
   (lin3w48_pow.mulU (lin3w48_pow.powU (lin3w48_pow.upN (paired,0)) 42629804283579527936113609670428727605411633608292077623944321) (lin3w48_pow.upN (21872858140413428522621029009188802367455236966533985389383286619652189450308095432617623552*N1,0)))
   (lin3w48_pow.mulD (lin3w48_pow.dnN (N2,0)) (1,3153883734865644914130357599901588467883577075797694738084833959))).
 - apply lin3w48_pow.mulU_ok;[apply Z.pow_nonneg;exact lin3w12_root.paired_pos|vm_compute;discriminate| |].
   + apply lin3w48_pow.powU_ok;[exact lin3w12_root.paired_pos|exact lin3w12_root.paired_up].
   + apply lin3w48_pow.UB_const. vm_compute. discriminate.
 - apply lin3w48_pow.mulD_ok;[apply lin3w48_pow.LB_const|apply lin3w48_pow.LB_two];vm_compute;discriminate.
 - vm_compute. reflexivity.
Qed.
Lemma over_number104 : (lam2*2^30+1)*2^3153883734865644914130357599901588467883577075797694738084833959<=paired^42629804283579527936113609670428727605411633608292077623944321*(muL lam2*(cL20*4096*21872858140413428522621029009188802367455236966533985389383286619652189450308095432617623552)).
Proof.
 apply (lin3w48_pow.le_bounds _ _
   (lin3w48_pow.mulU (lin3w48_pow.upN (lam2*2^30+1,0)) (1,3153883734865644914130357599901588467883577075797694738084833959))
   (lin3w48_pow.mulD (lin3w48_pow.powD (lin3w48_pow.dnN (paired,0)) 42629804283579527936113609670428727605411633608292077623944321) (lin3w48_pow.dnN (muL lam2*(cL20*4096*21872858140413428522621029009188802367455236966533985389383286619652189450308095432617623552),0)))).
 - apply lin3w48_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;vm_compute;discriminate| |].
   + apply lin3w48_pow.UB_const. vm_compute. discriminate.
   + apply lin3w48_pow.UB_two. vm_compute. discriminate.
 - apply lin3w48_pow.mulD_ok;[apply lin3w48_pow.powD_ok;exact lin3w12_root.paired_dn|apply lin3w48_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma toll_number104 : (lam2*2^37)*2^3153883734865644914130357599901588467883577075797694738084833959<=paired^42629804283579527936113609670428727605411633608292077623944321*(3*lam2*(cL20*4096*21872858140413428522621029009188802367455236966533985389383286619652189450308095432617623552)).
Proof.
 apply (lin3w48_pow.le_bounds _ _
   (lin3w48_pow.mulU (lin3w48_pow.upN (lam2*2^37,0)) (1,3153883734865644914130357599901588467883577075797694738084833959))
   (lin3w48_pow.mulD (lin3w48_pow.powD (lin3w48_pow.dnN (paired,0)) 42629804283579527936113609670428727605411633608292077623944321) (lin3w48_pow.dnN (3*lam2*(cL20*4096*21872858140413428522621029009188802367455236966533985389383286619652189450308095432617623552),0)))).
 - apply lin3w48_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;vm_compute;discriminate| |].
   + apply lin3w48_pow.UB_const. vm_compute. discriminate.
   + apply lin3w48_pow.UB_two. vm_compute. discriminate.
 - apply lin3w48_pow.mulD_ok;[apply lin3w48_pow.powD_ok;exact lin3w12_root.paired_dn|apply lin3w48_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma over_alg p m c l w : (l+1)*w<=p*(m*c) -> 0<w -> l*w<p*m*c.
Proof. intros H W. rewrite <-Z.mul_assoc. lia. Qed.
Lemma pk64 : 64<=pK 104. Proof. rewrite Turn.scale104. vm_compute. discriminate. Qed.
Theorem root_limit104 : rootLimit 104 (2*a104).
Proof.
 apply full_limit. rewrite (proj1 (paid_pair a104)),a104_val.
 apply sharp_limit;[repeat constructor|exact pk64|apply Z.pow_nonneg;exact lin3w12_root.paired_pos|].
 unfold base_power. rewrite Turn.scale104,Turn.yq104.
 pose proof limit_number104 as L. rewrite Z.mul_assoc in L. exact L.
Qed.
Theorem root_over104 : ~rootLimit 104 (S (2*a104)).
Proof.
 apply (lin3w13_rootg.over_limit 104 _ Turn.K104 pk64);rewrite (proj2 (paid_pair a104)),a104_val.
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;exact lin3w12_root.paired_pos|vm_compute;discriminate].
 - unfold base_power. rewrite Turn.scale104,Turn.yq104.
   apply over_alg;[exact over_number104|apply Z.pow_pos_nonneg;[reflexivity|vm_compute;discriminate]].
Qed.
Theorem root_date104 : rootDate 104=S (2*a104).
Proof. exact (lin3w13_rootg.date_between 104 _ Turn.K104 root_limit104 root_over104). Qed.
Lemma root_value104 : Z.of_nat (rootDate 104)=85259608567159055872227219340857455210823267216584155247888643.
Proof. rewrite root_date104. pose proof a104_val. lia. Qed.
Lemma root_mod104 : (rootDate 104 mod 4=3)%nat.
Proof. pose proof root_value104 as V. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. reflexivity. Qed.
Lemma root_before104 : (rootDate 104+3<=lastTurn 104)%nat.
Proof. apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,root_value104,Turn.turn_value104. vm_compute. discriminate. Qed.
Lemma toll_alg p l c b w : b*w<=p*(3*l*c) -> b*w<=3*(p*l*c).
Proof. intro H. replace (3*(p*l*c)) with (p*(3*l*c)) by ring. exact H. Qed.
Theorem toll104 : tollL (upperP 104)<=valueAt (lowD 104 3) (due 104 0%nat) (rootDate 104) (rootDate 104/2).
Proof.
 pose proof root_value104 as V. set (C:=rootDate 104) in *.
 assert (A:Z.of_nat (C/2)=42629804283579527936113609670428727605411633608292077623944321) by (rewrite Nat2Z.inj_div,V;reflexivity).
 assert (J:(C/2<=C)%nat) by (clear -A V;lia).
 assert (B:Z.of_nat (C-C/2)=42629804283579527936113609670428727605411633608292077623944321+1) by (rewrite Nat2Z.inj_sub by exact J;rewrite A,V;reflexivity).
 pose proof (gain_num lam2 C 42629804283579527936113609670428727605411633608292077623944321 1 ltac:(discriminate) ltac:(discriminate) A B) as G.
 rewrite Z.pow_1_r in G. fold paired in G.
 apply (lin3w24_rootg.over_toll 104 C (C/2) Turn.K104 pk64 J).
 unfold base_power. rewrite G,Turn.scale104,Turn.yq104. apply toll_alg. exact toll_number104.
Qed.
Lemma root_low104 : (12<=rootDate 104)%nat.
Proof. apply Nat2Z.inj_le. rewrite root_value104. vm_compute. discriminate. Qed.
Theorem final104 : Z.of_nat (lin3e668_law.finalCall (rootDate 104))=21314902141789763968056804835214363802705816804146038811972157%Z.
Proof.
 pose proof root_value104 as V. unfold lin3e668_law.finalCall. revert V. generalize (rootDate 104). intros C V.
 rewrite Nat2Z.inj_div,Nat2Z.inj_sub by lia. rewrite V. reflexivity.
Qed.
End Root.
Module Rows.
From Coq Require Import List ZArith.
Import ListNotations.
Definition us104 : list Z := [330082567332371209024964383716006622741503061680422300486100;82518482755988963711317311918754000118514136344777326570693;20629485751091525065698634252044032415210753872477318706378;5157363004222729064021780203226548602774061980810782169354;1289340223959875166589642107974438512654747771674378773862;322335023046497682479578695004597741909740142638839975859;80583753702657739336539919401225351118869763782862895612;20145938296979021363919049121940165790362025638685522817;5036484566201917063309916666039835563585746646015929978;1259121141047801874476530214320900500123150122051100069;314780285230533131675376625265450464702602450557959210;78695071305669699360104385502764609422834967373900294;19673767826294700867608688429623203786475873495458291;4918441956566004968626143919054394809441822754797536;1229610489141021851639285152495977071267056979568969;307402622285225501002493126021398247913542512632806;76850655571304502631415271602087784672444331352405;19212663892826008619153317285132936241770702958407;4803165973206494839869548032877121739347665077755;1200791493301623252784963177694768739757560331747;300197873325405784622339305015923802824884746625;75049468331351444369715983165995639305751390787;18762367082837860980812193098499831183934841510;4690591770709465238226998106312515432702684302;1172647942677366309120746391058601211281160253;293161985669341577252936401794679824902048030;73290496417335394311530963200546801355819767;18322624104333848577776294722129003159602266;4580656026083462144437420800656769716191070;1145164006520865536108939395171974861940922;286291001630216384027208860980980117541050;71572750407554096006800591006994179513749;17893187601888524001700046236857866761465;4473296900472131000425005214533799308053;1118324225118032750106250907090908115616;279581056279508187526562701988818171939;69895264069877046881640673948210239422;17473816017469261720410168390240415880;4368454004367315430102542091509344969;1092113501091828857525635522499163802;273028375272957214381408880601155171;68257093818239303595352220148811554;17064273454559825898838055037110559;4266068363639956474709513759271867;1066517090909989118677378439817603;266629272727497279669344609954376;66657318181874319917336152488590;16664329545468579979334038122145;4166082386367144994833509530534;1041520596591786248708377382631;260380149147946562177094345655;65095037286986640544273586411;16273759321746660136068396600;4068439830436665034017099147;1017109957609166258504274784;254277489402291564626068693;63569372350572891156517171;15892343087643222789129290;3973085771910805697282320;993271442977701424320577;248317860744425356080142;62079465186106339020033;15519866296526584755006;3879966574131646188749;969991643532911547185;242497910883227886794;60624477720806971696;15156119430201742921;3789029857550435728;947257464387608929;236814366096902230;59203591524225555;14800897881056386;3700224470264094;925056117566021;231264029391503;57816007347873;14454001836966;3613500459239;903375114807;225843778699;56460944672;14115236165;3528809039;882202257;220550562;55137638;13784407;3446099;861522;215378;53842;13458;3362;838;207;49]%Z.
Theorem paid104 : lin3w48_c_w24_two.paidT 104 3153883734865644914130357599901588467883577075797694738084833959 21314902141789763968056804835214363802705816804146038811972157 21171816588647089804002383925263253811479107157376977966354421=true.
Proof. vm_compute. reflexivity. Qed.
Theorem table104 : lin3w48_c_w17_rest.restT 104 97 3153883734865644914130357599901588467883577075797694738084833959 21171816588647089804002383925263253811479107157376977966354421 5284086215304275943271746286534784943655577610999843678017838 1320468468343384375422536266571731079473640595654788210807848 us104=true.
Proof. rewrite <-lin3w48_fast.rest_eq,<-lin3xt5_base.restN_ok. vm_cast_no_check (eq_refl true). Qed.
Theorem child104 : lin3w48_c_w14_facts.childT 104 1320468468343384375422536266571731079473640595654788210807848 us104 97=true.
Proof. vm_compute. reflexivity. Qed.
Theorem front104 : lin3w48_c_w12_level.fronts 1320468468343384375422536266571731079473640595654788210807848 us104 97=lin3f27_link.F1.
Proof. vm_compute. reflexivity. Qed.
End Rows.
From Coq Require Import Arith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Local Open Scope nat_scope.
Theorem onehundredfour_from_entry src :
 let k:=104 in let q:=lin3e699_guard.lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 99 97 false (lin3v05_end.Wk 100 97) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS 100 97 (20+4*q) (3*P+7) (3*lin3e35_kap.PK k+8) (lin3v19_floor.resOf 100) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS 100 97 (20+4*q) (3*P+7) (3*lin3e35_kap.PK k+8).
Proof.
 exact (lin3x48_step.child_level_step_switch3 99 97 src _ _ _ _ _ _ eq_refl eq_refl ltac:(repeat constructor) ltac:(vm_compute;discriminate)
   Turn.switch_last104 Turn.parity104 Root.toll104 Root.root_low104 Root.root_before104 Root.root_mod104
   Turn.scale104 Root.final104 Rows.paid104 Rows.table104 Rows.child104 Rows.front104).
Qed.
Theorem onehundredfour_line (src:Q*tape) :
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 99 97 false (lin3v05_end.Wk 100 97) src ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry 100 97 dst.
Proof.
 intros Start Nx. destruct (onehundredfour_from_entry src Start Nx) as (dst & Run & Out & Hand).
 exists dst. split;[exact Run|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact Out|exact Hand].
Qed.
