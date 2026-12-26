From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e228_loop lin3e229_facts lin3e230_cross lin3e230_fire lin3e230_loop lin3e236_measure lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e237_cycle lin3e237_amount lin3e230_cost lin3e230_enter lin3e221_loop lin3e223_cycle lin3e224_rear lin3e226_space lin3e229_window lin3e229_test lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition linked3 ka N k i t l Rt rs y dst :=
 let st:=triple ka i t rs y in let P:=upperP ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let d:=balanceAt ka j v in let u0:=last rs 0%Z in
 exists g gf u x Bs rho m s inc,
 let G:=Z.to_N (thirdGap P gf) in
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) (Z.of_N G-Z.of_N (bOf (third ka) s)) (Z.of_N (deposit s m inc)) /\
 dst=upAt (front3 ka) (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs)) s (inc+m)%N
   G (den Rt 0inf).
Theorem meet_third n N k i t l Rt rs y c j w :
 let ka:=level n in let st:=triple ka i t rs y in let b:=thrice fourMore k in
 let u:=thrice nextEight i in let v:=thrice twoExtra t in
 (p4 (exitSize n)<=Z.of_nat y)%Z -> rs<>[] ->
 lifts ka w -> 2*b<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S (length rs))<=17*j ->
 Loop n N k i t l Rt (freshL rs y) c ->
 length (rsOf st)=S (S (length rs)) /\ ready4 ka i t rs y /\
 passesU ka w (balanceAt ka u v) st /\
 exists dst, c -[tm]->+ dst /\ linked3 ka N k i t l Rt rs y dst.
Proof.
 intros ka st b u v Y R W J V A L H.
 destruct (fresh_turns n N k i t l Rt rs y c j w Y W J V A L H)
   as (Len & Pass & F & G & Ready & top & P & H3).
 destruct (measured_loop n N b u v l Rt st top y w H3 F Pass G)
   as (dst & Q & rs0 & g & gf & a & x & Bs & rho & m & s & inc & E & C & B & T & M & D & Z0).
 assert (S0a:trainGap st=g) by (rewrite E;reflexivity).
 assert (S1a:backGap st=gf) by (rewrite E;reflexivity).
 pose proof (measure_cycle ka i t rs y g gf rho m s inc ltac:(unfold ka,level;lia)
   R Ready S0a S1a D M) as Values.
 split;[exact Len|]. split;[exact Ready|]. split;[exact Pass|].
 exists dst. split;[exact (progress_trans _ _ _ _ P Q)|].
 unfold linked3. cbv zeta. fold st b u v.
 exists g. exists gf,a,x,Bs,rho,m. exists s. exists inc.
 assert (Es:rsOf st=rs0) by (rewrite E;reflexivity). rewrite Es.
 exact (conj E (conj C (conj B (conj T (conj M (conj D (conj Values Z0))))))).
Qed.
