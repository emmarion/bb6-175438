From L3 Require lin3e137_cnt lin3e221_loop lin3e27_geo lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e653_find lin3e83_law lin3e92_inv lin3h05_origin lin3h92_meter lin3h94_fold lin3h94_tail lin3i31_line.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e137_cnt lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3e699_pin.measured.
From L3 Require Import lin3h94_tail lin3h94_fold lin3h05_origin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma pow_T r : exists t:Z, 256^Z.of_nat (S r)=255*(256*t+1)+1.
Proof.
 induction r as [|r [t E]].
 - exists 0. reflexivity.
 - exists (256*t+1). rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite E. ring.
Qed.
Lemma pow_lin x : 262144*(1+Z.of_nat x)<=4^Z.of_nat (9+x).
Proof.
 induction x as [|x IH].
 - reflexivity.
 - replace (Z.of_nat (9+S x)) with (Z.succ (Z.of_nat (9+x))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma kl_even n : (level n mod 4=1)%nat -> Nat.even (S n)=true /\ Nat.even (lin3e137_cnt.kL (S n))=true.
Proof.
 intro H. assert (EL:level n=(n+4)%nat) by (unfold level;lia). rewrite EL in H.
 pose proof (Nat.div_mod (n+4) 4 ltac:(lia)) as D. rewrite H in D.
 set (r:=((n+4)/4)%nat) in *. clearbody r.
 assert (N:n=(4*(r-1)+1)%nat) by lia. assert (R:(1<=r)%nat) by lia. clear D H EL.
 set (s:=(r-1)%nat) in *. assert (Es:S n=(2*(2*s+1))%nat) by lia.
 assert (Ev:Nat.even (S n)=true) by (apply Nat.even_spec;exists (2*s+1)%nat;exact Es).
 split;[exact Ev|].
 pose proof (lin3e137_cnt.kL_closed (S n)) as C. rewrite Ev in C.
 replace (Z.of_nat (S n+2)) with (4*Z.of_nat (S s)) in C by lia.
 rewrite Z.pow_mul_r in C by lia. change (4^4) with 256 in C.
 destruct (pow_T s) as [t T]. rewrite T in C.
 revert C. generalize (lin3e137_cnt.kL (S n)). intros k C.
 destruct (Nat.even k) eqn:E;[reflexivity|exfalso].
 assert (O:Nat.odd k=true) by (unfold Nat.odd;rewrite E;reflexivity).
 apply Nat.odd_spec in O. destruct O as [x Ox]. clear E T Ev. lia.
Qed.
Lemma kl_half n s : level n=(4*s+5)%nat -> exists x:Z, Z.of_nat (lin3e137_cnt.kL (S n))=2*(2*x+1+Z.of_nat s).
Proof.
 intro EL. assert (N:n=(4*s+1)%nat) by (unfold level in EL;lia).
 assert (Ev:Nat.even (S n)=true) by (apply Nat.even_spec;exists (2*s+1)%nat;lia).
 pose proof (lin3e137_cnt.kL_closed (S n)) as C. rewrite Ev in C.
 replace (Z.of_nat (S n+2)) with (4*Z.of_nat (S s)) in C by lia.
 rewrite Z.pow_mul_r in C by lia. change (4^4) with 256 in C.
 destruct (pow_T s) as [t T]. rewrite T in C.
 exists (125120*t+489-Z.of_nat s). revert C. generalize (lin3e137_cnt.kL (S n)). intros k C. lia.
Qed.
Lemma left_irr n : (level n mod 4=1)%nat -> Nat.even (S n)=true /\ lin3h94_tail.leftCountO true (S n)=1%nat.
Proof.
 intro H. destruct (kl_even n H) as (A & B). split;[exact A|]. exact (lin3h94_fold.left_line (S n) A B).
Qed.
Lemma lam_eight : 2^287<=lam2^8.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma last_small k : (3<=k)%nat -> 287*Z.of_nat (lin3h92_meter.lastTurnL k)<=8*lin3e83_law.pK k.
Proof.
 intro K.
 destruct (lin3e653_find.boundary_spec (lin3h92_meter.turnsOKL k) (P0K k)) as (_ & _ & B).
 fold (lin3h92_meter.lastTurnL k) in B.
 assert (P0:0<=lin3e83_law.pK k) by (unfold lin3e83_law.pK;lia).
 destruct (lin3h92_meter.lastTurnL k) as [|q];[lia|].
 pose proof (B q ltac:(lia)) as Ok. unfold lin3h92_meter.turnsOKL in Ok. apply Z.ltb_lt in Ok.
 unfold lin3h92_meter.chargeL,lin3h92_meter.measuredL in Ok.
 pose proof (lin3e92_inv.Yq_pos k K 17 4 ltac:(lia) ltac:(unfold expOK;lia)) as Y.
 revert Ok Y P0. generalize (lin3e83_law.pK k),(Yq k 17 4). intros p y Ok Y P0.
 set (Q:=Z.of_nat (S q)). assert (Q0:0<=Q) by (unfold Q;lia).
 assert (L0:0<lam2) by reflexivity.
 assert (Lq:lam2^Q<2^p).
 { replace (Z.of_nat (q+2)) with (Q+1) in Ok by (unfold Q;lia).
   rewrite Z.pow_add_r,Z.pow_1_r in Ok by lia.
   pose proof (Z.pow_pos_nonneg lam2 Q L0 Q0) as Pp. revert Ok Pp. generalize (lam2^Q),(2^p). intros a b Ok Pp.
   assert (a*1<=160*1021*256*1021*(y*(a*lam2))).
   { replace (160*1021*256*1021*(y*(a*lam2))) with (a*(160*1021*256*1021*y*lam2)) by ring.
     apply Z.mul_le_mono_nonneg_l;[lia|]. change lam2 with 68317413376. lia. }
   lia. }
 assert (A:(2^287)^Q<=(lam2^8)^Q) by (apply Z.pow_le_mono_l;split;[apply Z.pow_nonneg;lia|exact lam_eight]).
 assert (Bq:(lam2^Q)^8<(2^p)^8).
 { apply Z.pow_lt_mono_l;[lia|]. split;[apply Z.pow_nonneg;lia|exact Lq]. }
 rewrite <-!Z.pow_mul_r in A,Bq by lia. rewrite (Z.mul_comm Q 8) in Bq.
 assert (C:2^(287*Q)<2^(p*8)) by lia.
 apply (Z.pow_lt_mono_r_iff 2) in C;lia.
Qed.
Theorem line_room n : (level n mod 4=1)%nat -> (9<=level n)%nat ->
 let QL:=lin3h92_meter.lastTurnL (level n) in
 (8*QL+60<=lin3e137_cnt.kL (S n))%nat /\ (32*QL+200+4*level n<=P0K (level n))%nat.
Proof.
 intros H K QL.
 destruct (kl_even n H) as (Ev & _).
 pose proof (last_small (level n) ltac:(lia)) as Sm. fold QL in Sm.
 pose proof (lin3i31_line.pk_closed (level n) ltac:(lia)) as P.
 pose proof (lin3e137_cnt.kL_closed (S n)) as C. rewrite Ev in C.
 assert (EL:level n=(n+4)%nat) by (unfold level;lia).
 pose proof (pow_lin (n-5)) as W.
 replace (Z.of_nat (9+(n-5))) with (Z.of_nat (level n)) in W by lia.
 replace (Z.of_nat (level n)) with (Z.succ (Z.of_nat (S n+2))) in P,W by lia.
 rewrite Z.pow_succ_r in P,W by lia.
 unfold lin3e83_law.pK in Sm,P.
 revert Sm P C W. generalize (4^Z.of_nat (S n+2)),(P0K (level n)),(lin3e137_cnt.kL (S n)),QL.
 intros w p k q Sm P C W. rewrite EL. clear - Sm P C W K EL. lia.
Qed.
Local Open Scope nat_scope.
Theorem stop_room n : level n mod 4=1 -> 9<=level n ->
 let ka:=level n in let QL:=lin3h92_meter.lastTurnL ka in let kk:=pairsO true QL in let hh:=S (S (S kk)) in
 Nat.even (S n)=true /\ leftCountO true (S n)=1 /\
 2*pairsO true (S QL)<=cntA (S n) true /\ 2*kk+12<=cntA (S n) true /\
 fitsK ka (pairBase ka true kk+10) /\ 4<=turnsLeftO true (S n) hh /\ 4<=turnsLeftO true (S n) kk /\
 4<=turnsLeftO true (S n) (S kk).
Proof.
 intros H K ka QL kk hh.
 destruct (left_irr n H) as (Ev & Lc). destruct (line_room n H K) as (R1 & R2). fold ka QL in R1,R2.
 assert (Cn:cntA (S n) true=lin3e137_cnt.kL (S n)-1) by (unfold cntA;rewrite Ev;reflexivity).
 assert (Ek:kk=16+4*QL) by (unfold kk,pairsO;cbn [origin];lia).
 split;[exact Ev|]. split;[exact Lc|].
 split;[exact (lin3h92_meter.count_gen true n QL ltac:(lia))|].
 split;[lia|]. split.
 - unfold fitsK,PbK,pairBase,firstIndex,i0K. cbn [origin].
   pose proof (Nat.Div0.mul_div_le ka 2). revert H0. generalize (ka/2). intros h H0. lia.
 - split.
   + destruct (turns_specO true (S n) hh ltac:(unfold hh;lia)) as (_ & E). rewrite Lc in E. unfold hh in *. lia.
   + split.
     * destruct (turns_specO true (S n) kk ltac:(lia)) as (_ & E). rewrite Lc in E. lia.
     * destruct (turns_specO true (S n) (S kk) ltac:(lia)) as (_ & E). rewrite Lc in E. lia.
Qed.
Theorem turns_parity n s : level n=4*s+5 -> 9<=level n ->
 let kk:=pairsO true (lin3h92_meter.lastTurnL (level n)) in
 Nat.even (turnsLeftO true (S n) (S kk))=Nat.odd s.
Proof.
 intros EL K kk.
 assert (H:level n mod 4=1) by (rewrite EL;replace (4*s+5) with (1+(s+1)*4) by lia;rewrite Nat.Div0.mod_add;reflexivity).
 destruct (left_irr n H) as (Ev & Lc). destruct (line_room n H K) as (R1 & _).
 assert (Cn:cntA (S n) true=lin3e137_cnt.kL (S n)-1) by (unfold cntA;rewrite Ev;reflexivity).
 assert (Ek:kk=16+4*lin3h92_meter.lastTurnL (level n)) by (unfold kk,pairsO;cbn [origin];lia).
 destruct (turns_specO true (S n) (S kk) ltac:(lia)) as (_ & E). rewrite Lc in E.
 destruct (kl_half n s EL) as [x X].
 revert E. generalize (turnsLeftO true (S n) (S kk)). intros u E.
 destruct (Nat.even u) eqn:Eu;destruct (Nat.odd s) eqn:Os;try reflexivity;exfalso.
 - apply Nat.even_spec in Eu. destruct Eu as [a Ea].
   assert (Es:Nat.even s=true) by (rewrite <-Nat.negb_odd,Os;reflexivity).
   apply Nat.even_spec in Es. destruct Es as [b Eb]. lia.
 - assert (Ou:Nat.odd u=true) by (unfold Nat.odd;rewrite Eu;reflexivity).
   apply Nat.odd_spec in Ou. destruct Ou as [a Ea].
   apply Nat.odd_spec in Os. destruct Os as [b Eb]. lia.
Qed.
