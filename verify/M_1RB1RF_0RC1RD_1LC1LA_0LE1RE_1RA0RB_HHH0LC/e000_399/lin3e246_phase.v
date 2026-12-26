From BusyCoq Require TM.
From L3 Require Import lin3e9_inv lin3e20_asc lin3e20_zone lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts lin3e230_cross lin3e230_loop lin3e236_measure lin3e236_turns lin3e236_deposit lin3e238_cross.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e230_cost lin3e245_fire lin3e245_last lin3e245_test lin3e233_middle lin3e245_cross lin3e245_meet lin3e246_narrow lin3e246_middle lin3e246_short lin3e237_amount lin3e232_odd.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e190_merge lin3e194_cut lin3e223_cycle lin3e224_rear.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition FourthPhase ka N k i t l rs y d z a (stage:side -> BinNums.N -> BinNums.N -> BinNums.N -> Prop) :=
 let st:=triple ka i t rs y in let P:=upperP ka in let Q:=front3 ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let e:=balanceAt ka j v in let u0:=last rs 0%Z in
 exists g gf u x Bs rho m s inc h hf Bs' rho' m' s' inc',
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka e (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka e st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) d (Z.of_N (deposit s m inc)) /\
 z=(rsOf z,topSix ka,Some h,Some hf) /\
 labels3 ka d (rsOf z) s (inc+m)%N Bs' /\ ge2 Bs' /\
 measured4 ka (frontLast ka d z) h rho' m' s' inc' /\
 (Z.of_nat a<=2*thirdGap Q hf)%Z /\
 stage
   (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs)) (btoks Bs'))
   s' (inc'+m')%N (Z.to_N (thirdGap Q hf)).
Definition stoppedOdd q r dst l s m G :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q (atOdd q s G) /\
 dst=scene F j l (B-(cellsFN F j+h)) h r.
Theorem fourth_stop ka N k i t l Rt rs y d z a w c :
 3<=ka -> passes3 ka w d z -> narrow3 ka d z -> short4 ka z ->
 FourthAt ka N k i t l Rt rs y d z a c ->
 exists dst, c -[tm]->* dst /\
 FourthPhase ka N k i t l rs y d z a (stoppedOdd (fourthSize ka) (den Rt 0inf) dst).
Proof.
 intros K P A H (g & gf & u & x & Bs & rho & m & s & inc & h & hf & Bs' &
    rho' & m' & s' & inc' & E & J & L & T & M & Y & D & Z0 & L' & T' & M' & Y' & ->).
 destruct z as [[[ss b] oa] ob]. cbn [rsOf fst] in Z0. injection Z0 as -> -> ->.
 destruct P as (U & _).
 destruct (child_middle ka _ _ _ _ _ _ hf K (proj1 M') U A ltac:(clear - Y';lia) H)
    as (Range & B).
 destruct (stop_odd (Pnx (front3 ka)) s' (inc'+m')%N _ (proj1 (proj1 M')) B) as (C & Run).
 specialize (Run (ls (ls (relayLeft ka N (thrice fourMore k) (thrice nextEight i)
   (thrice twoExtra t) l) (btoks Bs)) (btoks Bs')) (den Rt 0inf)).
 eexists. split;[exact Run|].
 exists g,gf,u,x. exists Bs,rho,m,s,inc. exists h,hf,Bs',rho'. exists m',s',inc'.
 split;[exact E|]. split;[exact J|]. split;[exact L|]. split;[exact T|].
 split;[exact M|]. split;[exact Y|]. split;[exact D|]. split;[reflexivity|].
 split;[exact L'|]. split;[exact T'|]. split;[exact M'|]. split;[exact Y'|].
 exact (conj C (conj Range eq_refl)).
Qed.
