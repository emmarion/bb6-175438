From L3 Require lin3b1_jump lin3e190_merge lin3e216_room lin3e221_loop lin3e223_place lin3e224_cross lin3e224_guard lin3e226_space lin3e226_train lin3e227_relay lin3e227_upper lin3e228_free lin3e228_loop lin3e228_two lin3e229_facts lin3e229_trails lin3e230_cost lin3e230_fire lin3e230_tight lin3e236_measure lin3e271_full lin3e348_residue lin3e34_tr lin3e350_issue lin3e353_low lin3e38_fin lin3e38_lvl lin3e38_up lin3e39_inst lin3e42_fast lin3e93_sweep lin3t_round.
From L3 Require Import lin3e34_tr lin3e38_up lin3e227_relay lin3e216_room.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e230_cost lin3e221_loop.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge lin3e230_fire lin3e229_facts lin3e223_place lin3e236_measure lin3e42_fast lin3e38_fin lin3e229_trails lin3e353_low lin3e350_issue lin3e348_residue lin3e271_full lin3e39_inst lin3e38_lvl lin3e224_guard lin3e224_cross lin3e226_train lin3e226_space lin3e228_free lin3e228_loop lin3e228_two lin3e227_upper lin3e230_tight lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Classified ka d st y := forall rs g gf rho m s inc,
 st=(rs,bigSix ka,Some g,Some gf) ->
 measured ka (highLast ka d st) g rho m s inc ->
 (Z.of_nat y<=2*thirdGap (upperP ka) gf)%Z ->
 (Z.of_nat (mass (FO (third ka) t1) s (N.to_nat (inc+m))
    (N.to_nat (Z.to_N (thirdGap (upperP ka) gf)))) mod 4=(Z.of_nat y-1) mod 4)%Z.
Local Opaque lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv tollL lin3r13_psi.psi newLv bigSix lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
Theorem classify_train n y a i t j :
 let ka:=level n in let st:=afterL ka a (N.of_nat (y-2)) in
 let i1:=nextEight i in let t1:=twoExtra t in
 let i2:=nextEight i1 in let t2:=twoExtra t1 in
 let st1:=advance ka i t st in let st2:=twoTurns ka i t st in
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z ->
 upperOK ka a -> window ka i t (S (S j)) -> 2<=j ->
 Aligned ka i t st -> Aligned ka i1 t1 st1 -> Aligned ka i2 t2 st2 ->
 low_res ka -> Classified ka (balanceAt ka i2 t2) st2 y.
Proof.
 intros ka st i1 t1 i2 t2 st1 st2 (L & U) O A J P Q R.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (after_two ka i t st I) as (_ & _ & X & Y & _).
 fold st1 in X. fold st2 in Y. change (length (rsOf st1)=1) in X.
 change (length (rsOf st2)=2) in Y.
 pose proof (window_next _ _ _ _ A ltac:(lia)) as B.
 pose proof (window_next _ _ _ _ B J) as C.
 destruct (window_info _ _ _ _ st K A ltac:(change (1<=17*S (S j));lia)) as (_ & F).
 destruct (window_info _ _ _ _ st1 K B ltac:(lia)) as (_ & F').
 destruct (window_info _ _ _ _ st2 K C ltac:(lia)) as (_ & F'').
 assert (Pos:(0<=a)%Z) by exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (lvk2_K ka K))))) (proj1 (proj2 O))).
 intros Res rs g gf rho m s inc E Me Paid.
 set (p:=upperP ka).
 set (b:=highLast ka (balanceAt ka i t) st).
 set (c:=highLast ka (balanceAt ka i1 t1) st1).
 pose proof (proj1 (high_last _ _ _ K P F)) as Bb.
 pose proof (proj1 (high_last _ _ _ K Q F')) as Bc.
 pose proof (proj1 (high_last _ _ _ K R F'')) as Bx.
 change (boundedU ka b) in Bb. change (boundedU ka c) in Bc.
 assert (E1:Some (train_cost p b c)=Some g) by exact (f_equal (fun z:lst=>snd (fst z)) E).
 assert (E2:Some (frozen p y a b)=Some gf) by exact (f_equal snd E).
 injection E1 as E1. injection E2 as E2.
 pose proof (low_one ka _ _ _ K Res Bb Bc Bx) as T. fold p in T. rewrite E1 in T.
 pose proof (low_mass _ _ _ _ _ _ _ (Z.to_N (thirdGap p gf)) Me T) as D.
 assert (Size:p+p+7<=exitSize n).
 { clear. pose proof (proj1 (exit_scale n)). unfold exitSize,trainExit,qHigh,p,ka. lia. }
 assert (N:(Z.of_nat p mod 4=0)%Z) by
   (change (Z.of_nat (PL ka 1) mod 4=0)%Z;destruct (PL_mod4 ka 0);lia).
 pose proof (save_mod p (N.of_nat (y-2)) a b (regA_PL ka 1 K) N (fresh_rich _ _ _ Size L)
   Pos (proj1 (proj2 Bb)) (proj2 (proj2 Bb))) as S.
 change (thirdGap p (frozen p y a b) mod 4=Z.of_N (N.of_nat (y-2)) mod 4)%Z in S.
 rewrite E2 in S. fold p in Paid |- *.
 assert (Min:(2<=Z.of_nat y)%Z) by
   (clear - Size L;pose proof (compare_p4 1 (exitSize n) ltac:(lia)) as Lo;change (p4 1) with 4%Z in Lo;lia).
 clear - D S Min Paid. lia.
Qed.
