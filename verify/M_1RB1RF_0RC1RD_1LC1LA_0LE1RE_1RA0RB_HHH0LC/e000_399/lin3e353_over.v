From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e9_inv lin3e224_cross lin3e227_relay lin3e213_train lin3e229_test.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e230_cost lin3e232_short lin3e232_odd lin3e233_word lin3e233_middle lin3e233_pass lin3e234_scale lin3e234_paid lin3e234_down lin3e221_loop lin3e234_fall.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e107_cfold lin3e190_merge lin3e194_cut lin3e224_rear lin3e227_start lin3e230_cross lin3e230_fire lin3e20_asc lin3e229_facts lin3e223_place lin3e20_zone lin3e351_odd lin3e351_mass lin3e353_cancel lin3e236_measure lin3e236_deposit lin3e233_end lin3e232_psi lin3e232_high lin3e230_loop lin3e98_frz0 lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition preciseOver n N k i t l st y b r dst :=
 let ka:=level n in let P:=upperP ka in let d:=balanceAt ka i t in
 let q:=third ka in let p:=span3 n in let F:=FO q t1 in
 exists rs g gf u x Bs rho m s inc,
 let G:=Z.to_N (thirdGap P gf) in let h:=N.to_nat G in
 let U:=offset F s h in let j:=stopAt F U in let z:=remGap F U in
 let B:=mass F s (N.to_nat (inc+m)) h in
 let I:=atOdd q s G in let l':=relayLeft ka N k i t l in
 st=(rs,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d rs u x Bs /\ ge2 Bs /\ measured ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\ oddHit q j z (shortOdd q s G) /\
 lin3e233_middle.middle q I /\
 exists a X amount,
 let tail:=evenRemain n I b in let f:=even3 n in
 Rep (firstOdd q I) X (N.of_nat z) /\
 amount=(B-(cellsFN F j+z))+clS (firstOdd q I) X+z+olen1 (lastObj p (paid3 n))+(b-paid3 n) /\
 (Z.of_N a=5+Z.of_nat amount+evenValue n I b+lin3e190_merge.bias [] f tE)%Z /\
 (2<=a)%N /\ (8*p4 f<=Z.of_nat tail)%Z /\
 ((Z.of_N a+Z.of_nat tail-Z.of_nat (Nfz (depositSize n))) mod 4=(Z.of_nat B+Z.of_nat b) mod 4)%Z /\
 dst=overflow3 l' Bs f a tail r.
Theorem precise_down n N k i t l Rt st y b r c w :
 let ka:=level n in let d:=balanceAt ka i t in
 tailAt n (paid3 n) (lin3e234_paid.far3 n b r)=den Rt 0inf -> paid3 n<=b ->
 (16*p4 (even3 n)<=Z.of_nat b)%Z ->
 passesU ka w d st -> tooShort ka st -> smallWindow ka d st ->
 MeasuredAt ka N k i t l Rt st y c ->
 exists dst, c -[tm]->+ dst /\ preciseOver n N k i t l st y b r dst.
Proof.
 intros ka d Rear Paid High Pass Short Win
  (rs & g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & Me & V & ->).
 pose proof (proj1 Me) as J.
 assert (K:3<=ka) by (unfold ka,level;lia).
 subst st. destruct Pass as (Y & Limit & _).
 pose proof (fired_large _ _ _ _ _ _ _ K J Limit) as P.
 assert (F:(0<=thirdGap (upperP ka) gf)%Z) by (clear - V;lia).
 pose proof (fired_middle ka _ _ _ _ _ _ gf K J Y Win F Short) as M.
 change (2*thirdGap (upperP ka) gf<p4 (third ka))%Z in Short.
 assert (D:(Z.of_N (Z.to_N (thirdGap (upperP ka) gf))<psi (FO (third ka) tE) s)%Z).
 { rewrite Z2N.id by exact F. clear - Short P. lia. }
 destruct (stop_odd (Pnx (upperP ka)) s (inc+m)%N _ (proj1 J) D) as (Hit & Run).
 set (l':=ls (relayLeft ka N k i t l) (btoks Bs)).
 specialize (Run l' (den Rt 0inf)).
 pose proof (proj2 (train_scale n)) as Scale. fold ka in Scale.
 set (G:=Z.to_N (thirdGap (upperP ka) gf)) in *.
 set (q:=third ka) in *.
 set (I:=atOdd q s G) in *.
 set (f:=FO q t1).
 set (B:=mass f s (N.to_nat (inc+m)) (N.to_nat G)).
 set (j:=stopAt f (offset f s (N.to_nat G))).
 set (z:=remGap f (offset f s (N.to_nat G))).
 destruct (odd_exact q j z s G ltac:(clear - Scale;destruct Scale;lia) Hit M)
   as (X & RX & Cells & Scene).
 destruct (vobjXC_ok _ _ _ (end3 q (span3 n) I (paid3 n) Scale M (Z.eq_le_incl _ _ (eq_sym (paid3_eq n))))
   X _ RX l' (B-(cellsFN f j+z)) (lin3e234_paid.far3 n b r))
   as (W & Z & v & R & Walk & Balance).
 rewrite Nat2N.id in Walk,Balance.
 destruct (down3 n I b W Z v M High R (relayLeft ka N k i t l) Bs r)
   as (a & Ge & Tail & Price & End).
 assert (Obj:scene f j l' (B-(cellsFN f j+z)) z (den Rt 0inf) -[tm]->*
    cfgS (lin3e233_end.after3 q (span3 n) I (paid3 n)) W l' v
    ([S0]^^(N.to_nat Z) *> lin3e234_paid.far3 n b r)).
 { unfold f. rewrite <-Rear,Scene,tail3. exact Walk. }
 eexists. split;[exact (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run Obj) End)|].
 exists rs,g,gf,u,x. exists Bs,rho,m,s,inc.
 split;[reflexivity|]. split;[exact C|]. split;[exact L|]. split;[exact T|].
 split;[exact Me|]. split;[exact V|]. split;[exact Hit|]. split;[exact M|].
 set (amount:=full KE [] W v (N.to_nat Z+(b-paid3 n))) in *.
 change (v+cl KE [] W+N.to_nat Z=
   B-(cellsFN f j+z)+clS (firstOdd q I) X+z+olen1 (lastObj (span3 n) (paid3 n))) in Balance.
 exists a,X,amount. split;[exact RX|]. split.
 - unfold amount,full. rewrite Nat.add_assoc. exact (f_equal (fun x=>x+(b-paid3 n)) Balance).
 - split;[exact Price|]. split;[exact Ge|]. split;[exact Tail|]. split;[|reflexivity].
   assert (Fits:cellsFN f j+z<=B) by exact (fits_stop f s (N.to_nat (inc+m)) (N.to_nat G) (or_intror eq_refl) (proj1 J)).
   assert (Sum:amount=B+olen1 (lastObj (span3 n) b)).
   { unfold amount,full. rewrite Nat.add_assoc. rewrite Balance.
     change (clS (firstOdd q I) X=cellsFN f j) in Cells. rewrite Cells.
     unfold lastObj. cbn [olen1]. rewrite !Nat2N.id. clear - Fits Paid. lia. }
   rewrite Sum in Price. pose proof (four_pos (even3 n)).
   exact (overflow_sum n I b a B ltac:(clear - Tail H;lia) Price).
Qed.
