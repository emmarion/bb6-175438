From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e16_res lin3e36_res lin3e78_old.
Import ListNotations.
From L3 Require Import lin3e36_resK lin3e83_law lin3e92_crossz lin3e480_prices lin3e134_tok lin3e484_both lin3e212_merge lin3e484_front lin3e484_place lin3e485_landing lin3e362_place lin3e362_gate lin3e480_cost lin3e92_wok lin3e115_entry.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fits_early ka : 5<=ka -> fitsK ka (2*ka+4).
Proof.
 intro K. pose proof (lin3e36_res.lK_lin ka ltac:(lia)).
 pose proof (Pb_val ka ltac:(lia)). pose proof (Nat.Div0.mul_div_le ka 2).
 unfold fitsK,i0K. lia.
Qed.
Lemma early_cap ka i : 5<=ka -> 8<=i<=2*ka -> (capK ka<=tokJ ka i 2)%Z.
Proof.
 intros K I. destruct (le_dec 6 ka) as [H|H].
 - exact (proj1 (early_price ka i 2 H ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))).
 - assert (ka=5) by lia. subst ka. assert (i=8 \/ i=9 \/ i=10) by lia.
   destruct H0 as [->|[->| ->]];apply Z.leb_le;vm_compute;reflexivity.
Qed.
Lemma ready_regular ka i a : 5<=ka -> 6<=i -> i+2<=2*ka -> i=i0K ka+a ->
 can_enter ka a.
Proof.
 intros K I J E.
 assert (A:i6K ka a=i+2) by (unfold i6K;lia).
 assert (M:2*(i+2)>=ka+7) by (unfold i0K in E;
    pose proof (Nat.div_mod ka 2 ltac:(lia));pose proof (Nat.mod_upper_bound ka 2 ltac:(lia));lia).
 split;[exact (first_token ka (2*ka+4) a ltac:(lia) (fits_early _ K) ltac:(lia))|].
 rewrite A. split.
 - unfold valOK,hS. destruct (Nat.odd ka) eqn:O;[lia|].
   assert (B:Nat.even ka=true) by (unfold Nat.odd in O;destruct (Nat.even ka);[reflexivity|discriminate]).
   apply Nat.even_spec in B. destruct B. lia.
 - exact (early_cap ka (i+2) K ltac:(lia)).
Qed.
Theorem place_early ka i l m w r :
 5<=ka -> 6<=i -> i+2<=2*ka -> 4096<=m ->
 (Z.of_nat m-1=charge_at ka (i+2)+Z.of_nat w)%Z ->
 walkS (resN l [lin3e78_old.chk ka (i+2);lin3e78_old.chk ka (S (i+2))])
    [Z.to_N (amount ka i)] (N.of_nat (5+m)) r -[tm]->+
 pair_paid ka (i+2) l w r.
Proof.
 intros K I B M W. destruct (le_dec (S i) (i0K ka)) as [J|J].
 - assert (H:10<=ka) by (unfold i0K in J;pose proof (Nat.Div0.mul_div_le ka 2);lia).
   rewrite open_walk.
   eapply progress_trans;[exact (before_next ka i l _ ltac:(lia) J)|].
   exact (pay_child ka (i+2) l m w r ltac:(lia) ltac:(lia) (landing_both ka (i+2) H ltac:(lia)) M W).
 - set (a:=i-i0K ka).
   assert (T:i=i0K ka+a) by (unfold a;lia).
   assert (V:i+2=i0K ka+(a+2)) by lia.
   pose proof (fits_early ka K) as F. assert (H:3<=ka) by lia.
   pose proof (ready_regular ka i a K I ltac:(lia) T) as C.
   rewrite V in W |- *. unfold pair_paid.
   rewrite T,(aligned_amount ka a _ H F ltac:(lia)),
     (aligned_amount ka (a+2) _ H F ltac:(lia)).
   exact (place_two ka _ a m w l r H F ltac:(lia) C M W).
Qed.
