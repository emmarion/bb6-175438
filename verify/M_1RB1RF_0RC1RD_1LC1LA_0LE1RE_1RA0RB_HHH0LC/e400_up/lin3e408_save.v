From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e223_cycle lin3e221_loop lin3e255_run lin3e236_turns lin3e137_cnt lin3e368_origin lin3e228_two lin3e25_body lin3e373_return lin3e371_drain lin3e236_back lin3e372_entry lin3e372_blank lin3e368_opening lin3e366_join lin3e373_cost lin3e375_entry lin3e375_size lin3e375_bounds lin3e238_cross lin3e377_exit lin3e408_resume lin3e408_fund.
Import ListNotations.
From L3 Require Import lin3e407_stack.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition savedFar_tag n r lim (extra:Z) (_:nat) Rt :=
 let ka:=level n in let p:=middleSize n in
 exists g, tagged lim (extra+needFar (branch n) (even4 ka) p) g /\
 rearIn (branch n) p g r=den Rt 0inf.
Theorem save_regular_tag n r lim extra :
 let ka:=level n in
 let z:=jumpSize ka (throughD ka (depthD ka)) in
 branch n=false -> Fin r -> initialTests n ->
 firstStop n (reserved_tag ka r lim (extra+needFar false (even4 ka) z)) ->
 available n (savedFar_tag n r lim extra).
Proof.
 intros ka z Branch R (W & _) (l & v & h & Rt & c & mid & src & V & ((Tail & Budget) & Rem) &
   P & _ & Q & (_ & Al & I0 & _ & Id & _) & X &
   (Len & _ & Pass & Ready) & _ & _ & Short & Small & Stop).
 set (i:=atIndex n) in *. set (t:=atWait n) in *.
 set (st:=triple ka i t [] v).
 assert (W3:window ka (i+24) (t+6) 2).
 { exact (window_tail ka i t 2 3 W (le_n _)). }
 assert (J:2*fourMore (atPair n+12)<=cntA (S n) (branch n)).
 { pose proof (kL_ge (S n)). unfold fourMore,atPair,lin3e368_origin.origin,cntA.
   destruct (branch n), (Nat.even (S n));lia. }
 pose proof (proj2 (proj2 (proj2 Ready))) as (_ & Fit).
 replace (thrice nextEight i) with (i+24) in Fit by (unfold thrice,twice,nextEight;lia).
 replace (thrice twoExtra t) with (t+6) in Fit by (unfold thrice,twice,twoExtra;lia).
 pose proof (scales_jump ka) as Scale.
 destruct (priced_db_tag ka (i+24) (t+6) _ Rt st v src 3 _ h r ltac:(unfold ka,level;lia)
   Al Fit Scale Tail Budget Pass Short Small Stop) as (m & Move & Data).
 destruct (resume_priced_tag n (branch n) (atPair n+12) (i+24) (t+6) l st _ h r m I0 Id J W3 Al Fit R Scale Data)
   as (y & f & R1 & dst & (Range & Cost) & Rear & Count & Run & Tower).
 specialize (Tower 0 0 0 []). rewrite as_fresh,Nat2N.id in Tower,Count.
 exists l,y,R1. eexists. exists dst.
 split;[unfold middleSize;rewrite Branch;exact (even_cap _ _ Range)|].
 split.
 - unfold savedFar_tag,middleSize. rewrite Branch. exists f.
   split;[unfold tagged in *;clear - Rem Cost;unfold z,ka in *;lia|exact Rear].
 - split.
   + exact (eq_trans Count Len).
   + split;[exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q
    (progress_trans _ _ _ _ X (evstep_progress_trans _ _ _ _ Move Run))))|].
   unfold freshState,i,t,atPair,atIndex,atWait in *. destruct (branch n);exact Tower.
Qed.
