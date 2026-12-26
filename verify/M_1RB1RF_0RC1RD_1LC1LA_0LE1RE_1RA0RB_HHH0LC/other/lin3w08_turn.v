From L3 Require lin3e92_crossz lin3w08_pow.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e653_find lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK P0K Z.pow.
Theorem line_band k q :
 0<Yq k 17 4 -> 0<Z.of_nat q<pK k ->
 2^pK k<=chargeL k q -> chargeL k q<lam2*2^pK k -> lastTurnL k=q.
Proof.
 intros Y R A B. destruct q as [|p];[lia|].
 assert (C:chargeL k p<2^pK k).
 { rewrite (charge_stepL k p Y) in B. revert B. generalize (chargeL k p),(2^pK k). unfold lam2. intros. lia. }
 assert (T:forall q, turnsOKL k q=true <-> (q<=p)%nat).
 { intro q. unfold turnsOKL. rewrite Z.ltb_lt. split.
   - intro H. destruct (le_lt_dec q p) as [L|L];[exact L|exfalso].
     pose proof (charge_monoL k (S p) q Y L) as M. lia.
   - intro L. pose proof (charge_monoL k q p Y L) as M. lia. }
 destruct (lin3e653_find.boundary_spec (turnsOKL k) (P0K k)) as (L & E & Bf). fold (lastTurnL k) in L,E,Bf.
 change (pK k) with (Z.of_nat (P0K k)) in R. clear A B C.
 destruct (Nat.lt_trichotomy (lastTurnL k) (S p)) as [D|[D|D]];[|exact D|].
 - exfalso. destruct E as [E|E];[lia|].
   assert (X:turnsOKL k (lastTurnL k)=true) by (apply T;lia). congruence.
 - exfalso. pose proof (Bf (S p) D) as X. apply T in X. lia.
Qed.
Definition q17 : nat := (4096*(4096*218+513)+2073)%nat.
Lemma q17_val : Z.of_nat q17=3659536409.
Proof. unfold q17. lia. Qed.
Lemma scale17 : pK 17=131712330407.
Proof. rewrite lin3e92_crossz.pK_l. vm_compute. reflexivity. Qed.
Lemma y17_val : Yq 17 17 4=55916575504654373208510050674409472.
Proof. vm_compute. reflexivity. Qed.
Lemma y17_pos : 0<Yq 17 17 4.
Proof. vm_compute. reflexivity. Qed.
Lemma lam2_up : lin3w08_pow.UB lam2 (lin3w08_pow.lamU 0).
Proof. apply lin3w08_pow.UB_const. vm_compute. discriminate. Qed.
Lemma lam2_dn : lin3w08_pow.LB lam2 (lin3w08_pow.lamD 0).
Proof. apply lin3w08_pow.LB_const. vm_compute. discriminate. Qed.
Lemma meas17 : measuredL 17 q17=lam2^3659536411*55916575504654373208510050674409472.
Proof.
 unfold measuredL. rewrite y17_val.
 replace (Z.of_nat (q17+2)) with 3659536411 by (pose proof q17_val;lia). apply Z.mul_comm.
Qed.
Ltac up17 := apply (lin3w08_pow.pow_lt lam2 (lin3w08_pow.lamU 0));[vm_compute;discriminate|vm_compute;discriminate|exact lam2_up|vm_compute;reflexivity].
Ltac dn17 := apply (lin3w08_pow.pow_ge lam2 (lin3w08_pow.lamD 0));[vm_compute;discriminate|exact lam2_dn|vm_compute;reflexivity].
Lemma cross_up17 : lam2^3659536411*(5*256*1021*32*55916575504654373208510050674409472)<2^131712330407.
Proof. up17. Qed.
Lemma cross_dn17 : 2^131712330407<=lam2^3659536411*(5*1021*256*1021*55916575504654373208510050674409472).
Proof. dn17. Qed.
Lemma tight_dn17 : 2^131712330407<=lam2^3659536411*(1280*256*1021*55916575504654373208510050674409472).
Proof. dn17. Qed.
Lemma full_dn17 : 2^131712330407<=lam2^3659536411*(960*1021*1021*55916575504654373208510050674409472).
Proof. dn17. Qed.
Local Opaque Yq.
Theorem meter17 :
 let y:=measuredL 17 q17 in
 0<y /\ 32*(5*256*1021*y)<2^pK 17 /\ 2^pK 17<=5*1021*256*1021*y /\
 2^pK 17<=1280*256*1021*y /\ 4*2^pK 17<=3840*1021*1021*y.
Proof.
 cbv zeta. rewrite meas17,scale17.
 pose proof cross_up17 as A. pose proof cross_dn17 as B. pose proof tight_dn17 as C. pose proof full_dn17 as D.
 set (w:=lam2^3659536411) in *. set (p:=2^131712330407) in *.
 set (c:=55916575504654373208510050674409472) in *.
 assert (P:0<p) by (unfold p;clear;apply Z.pow_pos_nonneg;[reflexivity|vm_compute;discriminate]).
 clearbody p w c.
 assert (E:0<w*c).
 { revert B. replace (w*(5*1021*256*1021*c)) with (1334324480*(w*c)) by ring. generalize (w*c). clear - P. lia. }
 replace (w*(5*256*1021*32*c)) with (41820160*(w*c)) in A by ring.
 replace (w*(5*1021*256*1021*c)) with (1334324480*(w*c)) in B by ring.
 replace (w*(1280*256*1021*c)) with (334561280*(w*c)) in C by ring.
 replace (w*(960*1021*1021*c)) with (1000743360*(w*c)) in D by ring.
 revert A B C D E. generalize (w*c). clear. intros. lia.
Qed.
Lemma lam2_num : lam2=68317413376.
Proof. vm_compute. reflexivity. Qed.
Lemma range17 : 0<Z.of_nat q17<pK 17.
Proof. rewrite q17_val,scale17. split;reflexivity. Qed.
Theorem last17 : lastTurnL 17=q17.
Proof.
 destruct meter17 as (P & A & B & _).
 apply line_band;[exact y17_pos|exact range17| |].
 - unfold chargeL. revert P B. generalize (measuredL 17 q17),(2^pK 17). clear. intros. lia.
 - unfold chargeL. rewrite lam2_num. revert P A. generalize (measuredL 17 q17),(2^pK 17). clear. intros. lia.
Qed.
