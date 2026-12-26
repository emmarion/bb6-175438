From L3 Require Import lin3e248_decrease lin3e227_relay lin3e228_free lin3e228_loop lin3e229_test.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e239_mass lin3e230_cost lin3e232_short lin3e233_pass lin3e234_scale lin3e234_paid lin3e235_resume lin3e235_link lin3e235_price lin3e221_loop lin3e25_body lin3e234_fall lin3e239_amount lin3e36_res lin3e223_cycle.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e241_price lin3e230_fire lin3e229_facts lin3e223_place lin3e236_deposit lin3e98_frz0 lin3e353_class lin3e353_over lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem classified_resume z n N k i t l st y b r c j w :
 let ka:=level n in let d:=balanceAt ka i t in
 even3 n<=z -> (16*p4 z<=Z.of_nat b)%Z ->
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 lin3e228_loop.window ka i t j -> Aligned ka i t st -> fits ka d st -> Fin r ->
 passesU ka w d st -> tooShort ka st ->
 Classified ka d st y ->
 preciseOver n N k i t l st y b r c ->
 exists a g Rt, (Z.of_N a<=4*p4 (even3 n))%Z /\
 (p4 (even3 n)<=4*Z.of_N (a-2))%Z /\ ((8*p4 z<=Z.of_nat g)%Z /\ g<=b) /\
 ((Z.of_N a+Z.of_nat g-Z.of_nat (Nfz (depositSize n))) mod 4=(Z.of_nat y+Z.of_nat b-1) mod 4)%Z /\
 keep3 n g r=den Rt 0inf /\ resumed n N k i t l Rt st a c.
Proof.
 intros ka d Zlo Zhi I E J W A F R Pass Short Class
   (rs & g & gf & u & x & Bs & rho & m & s & inc & Z0 & C & L & T & O & V & H & M &
    a & X & amount & RepX & D & Y & S0a & Price & Cong & ->).
 pose proof (Class rs g gf rho m s inc Z0 O V) as MC.
 assert (Q:(Z.of_nat b<=Z.of_nat amount+p4 (span3 n))%Z).
 { pose proof (paid3_eq n) as Amount. clear - D Amount. lia. }
 pose proof (returned_large _ _ _ _ _ _ (proj2 (train_scale n)) M Q Y) as B.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj2 (proj2 (proj1 (high_last ka d st K A F)))) as Cap.
 rewrite Z0 in Pass,Short. destruct Pass as (Pass & _).
 rewrite <- Z0 in Pass.
 change (2*thirdGap (upperP ka) gf<p4 (third ka))%Z in Short.
 assert (G:(Z.of_N (Z.to_N (thirdGap (upperP ka) gf))<=p4 (third ka))%Z)
   by (clear - V Short;fold ka in V;lia).
 pose proof (fired_mass ka _ _ _ _ _ _ _ K Cap Pass (proj1 O) G) as Mass.
 pose proof (returned_upper n _ b _ X _ _ amount a M Mass (proj1 (proj2 (proj2 H))) RepX D Y) as Upper.
 pose proof (carry_reserve n z _ b Zlo M Zhi) as High.
 match type of Price with context [Z.of_nat ?v0] => set (v:=v0) in * end.
 assert (Z1:Fin (keep3 n v r)).
 { unfold keep3. apply Fin_app. apply Fin_pow. exact R. }
 destruct Z1 as (Rt & U).
 exists a,v,Rt. split;[exact Upper|]. split;[exact B|]. split;[exact (conj High (third_spend n _ b M))|]. split.
 { clear - Cong MC. fold ka in Cong. lia. } split;[exact U|].
 unfold overflow3. unfold keep3 in U. rewrite U. subst st.
 exact (return_loop n N k i t l _ u x Bs a Rt j I E J W A F C L T S0a (enough_B0 n a B)).
Qed.
