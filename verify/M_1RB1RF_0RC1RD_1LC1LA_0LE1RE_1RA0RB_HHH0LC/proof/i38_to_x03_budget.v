(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e137_to_e293_walk e20_to_xh4_ser e21_to_e196_balance e227_to_e373_lift e270_to_e615_leaf e407_to_e490_ten e415_to_e415_join
 e488_to_e607_rise e494_to_h10_route e83_to_e105_model e89_to_e493_accept e89_to_e701_range h90_to_h90_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3v20_room.
Import lin3e221_loop lin3e27_geo lin3e137_cnt lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3h94_tail lin3h94_fold
 lin3h05_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
 assert (N:n=(4*(r-1)+1)%nat) by lia. clear D H EL.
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
 { apply Z.pow_lt_mono_l;[(clear;lia)|]. split;[apply Z.pow_nonneg;lia|exact Lq]. }
 rewrite <-!Z.pow_mul_r in A,Bq by (clear - P0 Q Q0;lia). rewrite (Z.mul_comm Q 8) in Bq.
 assert (C:2^(287*Q)<2^(p*8)) by lia.
 apply (Z.pow_lt_mono_r_iff 2) in C;lia.
Qed.
Lemma last_five : (lin3h92_meter.lastTurnL 5<=213)%nat.
Proof.
 assert (F:lin3h92_meter.turnsOKL 5 213=false) by (vm_cast_no_check (eq_refl false)).
 destruct (lin3e653_find.boundary_spec (lin3h92_meter.turnsOKL 5) (P0K 5)) as (_ & _ & B).
 change (forall i, (i<lin3h92_meter.lastTurnL 5)%nat -> lin3h92_meter.turnsOKL 5 i=true) in B.
 apply Nat.nlt_ge. intro L. pose proof (B 213%nat L) as E. clear B L. rewrite F in E. discriminate E.
Qed.
Lemma line_room5 : (8*lin3h92_meter.lastTurnL 5+60<=lin3e137_cnt.kL 2)%nat /\ (32*lin3h92_meter.lastTurnL 5+200+4*5<=P0K 5)%nat.
Proof.
 pose proof last_five as A.
 pose proof (lin3e137_cnt.kL_closed 2) as C. change (Nat.even 2) with true in C. cbv iota in C. change (4^Z.of_nat (2+2)) with 256 in C.
 assert (P:Z.of_nat (P0K 5)=7847) by (vm_compute;reflexivity).
 revert A C P. generalize (lin3h92_meter.lastTurnL 5) (lin3e137_cnt.kL 2) (P0K 5). intros a b c A C P. split;lia.
Qed.
Theorem line_room n : (level n mod 4=1)%nat -> (5<=level n)%nat ->
 let QL:=lin3h92_meter.lastTurnL (level n) in
 (8*QL+60<=lin3e137_cnt.kL (S n))%nat /\ (32*QL+200+4*level n<=P0K (level n))%nat.
Proof.
 intros H K5 QL. destruct (Nat.eq_dec (level n) 5) as [E5|N5].
 { assert (En:n=1%nat) by (clear - E5;unfold level in E5;lia). subst n. exact line_room5. }
 assert (K:(9<=level n)%nat) by (clear - H K5 N5;pose proof (Nat.div_mod (level n) 4 ltac:(lia));lia). clear K5 N5.
 destruct (kl_even n H) as (Ev & _).
 pose proof (last_small (level n) ltac:(lia)) as Sm. fold QL in Sm.
 pose proof (lin3i31_line.pk_closed (level n) ltac:(lia)) as P.
 pose proof (lin3e137_cnt.kL_closed (S n)) as C. rewrite Ev in C.
 assert (EL:level n=(n+4)%nat) by (unfold level;(clear;lia)).
 pose proof (pow_lin (n-5)) as W.
 replace (Z.of_nat (9+(n-5))) with (Z.of_nat (level n)) in W by lia.
 replace (Z.of_nat (level n)) with (Z.succ (Z.of_nat (S n+2))) in P,W by lia.
 rewrite Z.pow_succ_r in P,W by lia.
 unfold lin3e83_law.pK in Sm,P.
 revert Sm P C W. generalize (4^Z.of_nat (S n+2)),(P0K (level n)),(lin3e137_cnt.kL (S n)),QL.
 intros w p k q Sm P C W. rewrite EL. clear - Sm P C W K EL. lia.
Qed.
Local Open Scope nat_scope.
Theorem stop_room n : level n mod 4=1 -> 5<=level n ->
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
End lin3v20_room.

Module lin3i38_budget.
Import lin3e27_geo lin3e35_kap lin3e83_law.
Local Notation turnsOKL := lin3h92_meter.turnsOKL.
Local Opaque P0K.
Local Transparent pK.
Lemma meter_pos k : 1<=Yq k 17 4.
Proof.
 unfold Yq,cqK,uK. rewrite !p2_pow.
 change (Z.of_nat (4-2)) with 2. change (4*Z.of_nat 17-6-8*2) with 46.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)).
 assert (1<=1021^2*2^46) by (vm_compute;discriminate). nia.
Qed.
Lemma charge_lateL k q : turnsOKL k q=true -> (35*(q+2)<P0K k)%nat.
Proof.
 unfold lin3h92_meter.turnsOKL,lin3h92_meter.chargeL,lin3h92_meter.measuredL,pK. rewrite Z.ltb_lt. intro H.
 pose proof (meter_pos k) as U.
 assert (L:2^35<=lam2) by (unfold lam2;lia).
 assert (V:2^(35*Z.of_nat (q+2))<=lam2^Z.of_nat (q+2)).
 { rewrite (Z.pow_mul_r 2 35) by lia. apply Z.pow_le_mono_l. lia. }
 assert (W:2^(35*Z.of_nat (q+2))<2^Z.of_nat (P0K k)).
 { refine (Z.le_lt_trans _ _ _ _ H).
   pose proof (Z.pow_pos_nonneg 2 (35*Z.of_nat (q+2)) ltac:(lia) ltac:(lia)) as Py.
   set (x:=lam2^Z.of_nat (q+2)) in *. clearbody x.
   set (y:=2^(35*Z.of_nat (q+2))) in *. clearbody y. set (Y:=Yq k 17 4) in *. clearbody Y. clear - U V Py.
   assert (X1:x<=Y*x) by nia. lia. }
 apply Z.pow_lt_mono_r_iff in W;lia.
Qed.
Local Opaque pK.
End lin3i38_budget.

Module lin3x03_budget.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e83_law lin3e137_cnt lin3e221_loop lin3e368_origin lin3e548_count lin3e653_find.
Local Notation turnsOKL := lin3h92_meter.turnsOKL.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque P0K cntA.
Lemma size_five k : (5<=k)%nat -> 2000+1000*Z.of_nat k<=pK k.
Proof.
 intro K. pose proof (lin3e92_crossz.uK_l k ltac:(lia)) as U. unfold lin3e83_law.uK in U. rewrite lin3e92_crossz.pK_l.
 assert (H:7000+3000*Z.of_nat k<=23*4^Z.of_nat k).
 { clear U. induction K as [|k K IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 lia.
Qed.
Theorem budget_lineU n Q :
 (5<=level n)%nat -> (lin3h05_origin.first_dateO true (level n)<=Q+2)%nat -> turnsOKL (level n) Q=true -> lin3h07_shift.budgetO true n Q.
Proof.
 intros K FD T. pose proof (lin3i38_budget.charge_lateL _ _ T) as B.
 pose proof (stack_size n) as C. pose proof (size_five (level n) ltac:(lia)) as D. unfold pK in C,D.
 split;[|split].
 - unfold lin3h05_origin.pairsO.
Local Transparent cntA.
unfold cntA in *.
Local Opaque cntA.
cbn [origin]. set (kl:=kL (S n)) in *. clearbody kl. set (p:=P0K (level n)) in *. clearbody p.
   set (k:=level n) in *. clearbody k. destruct (Nat.even (S n));lia.
 - unfold fitsK,PbK,pairBase,firstIndex,lin3h05_origin.pairsO,i0K. cbn [origin].
   pose proof (Nat.Div0.mul_div_le (level n) 2).
   set (p:=P0K (level n)) in *. clearbody p. set (k:=level n) in *. clearbody k. clear C. lia.
 - assert (E1:(lin3h05_origin.indexO true Q+8*2=17+8*(Q+2))%nat) by (unfold lin3h05_origin.indexO;cbn [origin];lia).
   assert (E2:(lin3h05_origin.countO true Q+2*2=2+2*(Q+2))%nat) by (unfold lin3h05_origin.countO;cbn [origin];lia).
   rewrite E1,E2.
   assert (F:(lin3h05_origin.first_dateO true (level n)<=Q+2)%nat).
   { exact FD. }
   apply (lin3h92_meter.gates_exactL (level n) Q ltac:(clear - K;lia) F). exact T.
Qed.
Local Opaque pK.
Theorem budget_beforeU n Q :
 (5<=level n)%nat -> (lin3h05_origin.first_dateO true (level n)<=Q+2)%nat -> (Q<lastTurnL (level n))%nat -> lin3h07_shift.budgetO true n Q.
Proof.
 intros K FD L. apply (budget_lineU n Q K FD).
 exact (proj2 (proj2 (lin3e653_find.boundary_spec (turnsOKL (level n)) (P0K (level n)))) Q L).
Qed.
End lin3x03_budget.
