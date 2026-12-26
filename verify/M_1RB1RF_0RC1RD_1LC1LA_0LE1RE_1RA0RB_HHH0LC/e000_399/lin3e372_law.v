From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e228_two.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e221_loop lin3e255_run lin3e369_depth lin3e368_origin lin3e236_turns lin3e236_fresh lin3e137_cnt lin3e372_split lin3e232_short lin3e232_high lin3e232_train lin3e227_relay lin3e372_fire lin3e368_opening lin3e372_entry lin3e372_guards lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition atStop n l v Rt dst :=
 let ka:=level n in let irr:=branch n in let k:=atPair n+12 in
 let i:=atIndex n in let t:=atWait n in
 let st:=triple ka i t [] v in let ds:=[root ka 0 0 0] in
 let left:=restAt ka irr (cntA (S n) irr) k l in
 fullRow ka i t [] v 3 /\
 path 3 ds ka i t [freshL [] v]=Some [st] /\
 path 4 ds ka i t [freshL [] v]=None /\
 tooShort ka st /\ smallWindow ka (balanceAt ka (i+24) (t+6)) st /\
 thirdStop ka 0 0 (i+24) (t+6) left Rt st v dst.
Theorem opening_collision n l v Rt c :
 let ka:=level n in let i:=atIndex n in let t:=atWait n in
 initialTests n -> (p4 (atSize n)<=Z.of_nat v<=16*p4 (atSize n))%Z ->
 atRow n l v Rt c ->
 exists mid dst, c -[tm]->+ mid /\
 TowerBoth n (branch n) (atPair n+12) (i+24) (t+6) l Rt
   [root ka 0 0 0] [triple ka i t [] v] mid /\
 mid -[tm]->+ dst /\ atStop n l v Rt dst.
Proof.
 intros ka i t (W & L) V H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (fresh_refusal 5 n (branch n) (atPair n) i t l Rt [] v c 2 3
    ltac:(lia) ltac:(change (3<4);lia) L W (le_n _) ltac:(change (2<=34);lia)
    (initial_space n) H) as (Full & Good & Bad & mid & P & Row).
 pose proof Full as (_ & _ & Pass & Ready).
 pose proof (window_checks ka i t 5 K W 0 ltac:(lia)) as C. rewrite !Nat.add_0_r in C.
 destruct (first_prices _ _ _ _ _ (initial_scale n) V C Ready) as (Fund & Short & Small).
 pose proof (proj2 (proj2 (proj2 Ready))) as (_ & Fit).
 replace (thrice nextEight i) with (i+24) in Fit by (unfold thrice,twice,nextEight;lia).
 replace (thrice twoExtra t) with (t+6) in Fit by (unfold thrice,twice,twoExtra;lia).
 destruct (fire_both _ _ _ _ _ _ _ _ _ _ _ Row Fit Pass Fund) as (m & Q & Third).
 destruct (at_train _ _ _ _ _ _ _ _ _ _ _ K Pass Short Third) as (dst & R & Stop).
 exists mid,dst. split;[exact P|]. split;[exact Row|].
 split;[exact (progress_evstep_trans _ _ _ _ Q R)|].
 exact (conj Full (conj Good (conj Bad (conj Short (conj Small Stop))))).
Qed.
