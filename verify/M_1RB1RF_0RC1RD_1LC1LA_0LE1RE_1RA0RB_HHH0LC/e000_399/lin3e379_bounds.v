From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e372_entry lin3e368_opening lin3e374_dates lin3e236_fresh lin3e375_size lin3e376_scalar lin3e376_carry lin3e376_guards lin3e377_date lin3e377_bridge lin3e377_prices lin3e377_step lin3e244_five.
Import ListNotations.
From L3 Require Import lin3e379_credit lin3e379_expose lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem restart_bound n l y g r c :
 initialTests n -> entryOne n l y g r c ->
 let '(v,_) := restartMap n y (farArg (branch n) (middleSize n) g) in
 (Z.of_nat v<=10*p4 (shape n))%Z.
Proof.
 intros Test (Price & Paid & Rt & rs & Len & Tail & Row).
 pose proof (date_four_guards _ Test) as (G & J & W).
 destruct (carry_both n (branch n) (pairsB (branch n) 2 4) (indexB (branch n) 2 4)
   (waitB (branch n) 2 4) l Rt rs y (middleSize n) c
   ltac:(intro X;rewrite X in Len;discriminate)
   ltac:(rewrite Len;lia) ltac:(rewrite Len;exact G) (middle_room n) Price J W (proj2 Test) Row)
   as (a & mid & (_ & _ & _ & _ & _ & _ & _ & Guard & _ & Size & _) & _ & U & _).
 rewrite Len in U,Size. rewrite <-U in Guard.
 pose proof (upper_both n _ _ Guard Size) as Cap.
 rewrite exact_mass in Cap.
 unfold restartMap,contactMap. cbv zeta.
 pose proof (four_pos (shape n)).
 unfold remB. lia.
Qed.
Lemma visits_three ka r y :
 visits ka r 1 3 (freshL [] y)=both3 ka r y.
Proof. reflexivity. Qed.
